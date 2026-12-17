// Copyright (c) 2019-2026 Provable Inc.
// This file is part of the snarkVM library.

// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at:

// http://www.apache.org/licenses/LICENSE-2.0

// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use super::*;

use crate::program::{
    FALCON512_CONTEXT_SIZE_IN_BYTES,
    FALCON512_MESSAGE_SIZE_IN_BYTES,
    FALCON512_PUBLIC_KEY_SIZE_IN_BYTES,
    FALCON512_SIGNATURE_SIZE_IN_BYTES,
};
use fn_dsa::{
    DomainContext,
    FN_DSA_LOGN_512,
    HASH_ID_RAW,
    KeyPairGenerator,
    KeyPairGenerator512,
    SHAKE256,
    SigningKey,
    SigningKey512,
    sign_key_size,
};
use snarkvm_ledger_block::Input;

/// The depth of the Merkle tree of Falcon-512 public keys in `falcon512_verify_member.aleo`.
const FALCON512_KEY_TREE_DEPTH: usize = 10;

/// A deterministic random source for the `fn-dsa` key generator and signer.
struct ShakeRng(SHAKE256);

impl ShakeRng {
    fn new(seed: &[u8]) -> Self {
        let mut shake = SHAKE256::new();
        shake.inject(seed);
        shake.flip();
        Self(shake)
    }
}

impl fn_dsa::CryptoRng for ShakeRng {}

impl fn_dsa::RngCore for ShakeRng {
    fn next_u32(&mut self) -> u32 {
        let mut bytes = [0u8; 4];
        self.fill_bytes(&mut bytes);
        u32::from_le_bytes(bytes)
    }

    fn next_u64(&mut self) -> u64 {
        let mut bytes = [0u8; 8];
        self.fill_bytes(&mut bytes);
        u64::from_le_bytes(bytes)
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.extract(dest);
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), fn_dsa::RngError> {
        self.fill_bytes(dest);
        Ok(())
    }
}

/// Returns a Falcon-512 public key derived from `seed`, and its signature on `message` with `context`.
fn sign_falcon512(seed: &[u8], message: &[u8], context: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let rng = &mut ShakeRng::new(seed);
    let mut signing_key = vec![0u8; sign_key_size(FN_DSA_LOGN_512)];
    let mut public_key = vec![0u8; FALCON512_PUBLIC_KEY_SIZE_IN_BYTES];
    KeyPairGenerator512::default().keygen(FN_DSA_LOGN_512, rng, &mut signing_key, &mut public_key);
    let mut signature = vec![0u8; FALCON512_SIGNATURE_SIZE_IN_BYTES];
    SigningKey512::decode(&signing_key)
        .expect("the generated signing key decodes")
        .sign(rng, &DomainContext(context), &HASH_ID_RAW, message, &mut signature)
        .expect("a valid signing key signs");
    (public_key, signature)
}

/// Returns a one-dimensional array of the given bytes.
fn byte_array(bytes: &[u8]) -> Value<CurrentNetwork> {
    Value::Plaintext(Plaintext::Array(
        bytes.iter().map(|byte| Plaintext::from(Literal::U8(U8::new(*byte)))).collect(),
        Default::default(),
    ))
}

/// Returns a minimal program that uses `falcon512.verify` in a finalize scope.
fn falcon512_verify_program() -> Program<CurrentNetwork> {
    let inputs = [
        FALCON512_SIGNATURE_SIZE_IN_BYTES,
        FALCON512_PUBLIC_KEY_SIZE_IN_BYTES,
        FALCON512_MESSAGE_SIZE_IN_BYTES,
        FALCON512_CONTEXT_SIZE_IN_BYTES,
    ]
    .iter()
    .enumerate()
    .map(|(index, length)| format!("    input r{index} as [u8; {length}u32].public;\n"))
    .collect::<String>();
    Program::from_str(&format!(
        r"
program falcon512_verify_test.aleo;

function verify:
{inputs}    async verify r0 r1 r2 r3 into r4;
    output r4 as falcon512_verify_test.aleo/verify.future;

finalize verify:
{inputs}    falcon512.verify r0 r1 r2 r3 into r4;
    assert.eq r4 true;

constructor:
    assert.eq true true;
"
    ))
    .unwrap()
}

/// Returns a minimal program that uses `falcon512.verify` in a function, on a private signature.
fn falcon512_verify_function_program() -> Program<CurrentNetwork> {
    Program::from_str(&format!(
        r"
program falcon512_verify_function.aleo;

function verify:
    input r0 as [u8; {FALCON512_SIGNATURE_SIZE_IN_BYTES}u32].private;
    input r1 as [u8; {FALCON512_PUBLIC_KEY_SIZE_IN_BYTES}u32].public;
    input r2 as [u8; {FALCON512_MESSAGE_SIZE_IN_BYTES}u32].public;
    input r3 as [u8; {FALCON512_CONTEXT_SIZE_IN_BYTES}u32].public;
    falcon512.verify r0 r1 r2 r3 into r4;
    output r4 as boolean.public;

constructor:
    assert.eq true true;
"
    ))
    .unwrap()
}

/// Returns a program whose function verifies a private signature with a private public key, and that the public key
/// is in a Merkle tree with a public root.
fn falcon512_verify_member_program() -> Program<CurrentNetwork> {
    let depth = FALCON512_KEY_TREE_DEPTH;
    let path = (0..depth)
        .map(|level| {
            let (node, parent) = (6 + level, 7 + level);
            format!("    call merkle_parent r{node} r5.siblings[{level}u32] r5.leaf_index_bits[{level}u32] into r{parent};\n")
        })
        .collect::<String>();
    let root = 6 + depth;
    let is_valid = root + 1;
    Program::from_str(&format!(
        r"
program falcon512_verify_member.aleo;

// The siblings of the path from a leaf to the root, and the bits of the leaf index from the leaf up.
struct merkle_proof:
    siblings as [field; {depth}u32];
    leaf_index_bits as [boolean; {depth}u32];

// Returns the parent of the node `r0` and its sibling `r1`, where `r2` is whether `r0` is a right child.
closure merkle_parent:
    input r0 as field;
    input r1 as field;
    input r2 as boolean;
    ternary r2 r1 r0 into r3;
    ternary r2 r0 r1 into r4;
    cast r3 r4 into r5 as [field; 2u32];
    hash.psd4.raw r5 into r6 as field;
    output r6 as field;

function verify:
    input r0 as [u8; {FALCON512_SIGNATURE_SIZE_IN_BYTES}u32].private;
    input r1 as [u8; {FALCON512_PUBLIC_KEY_SIZE_IN_BYTES}u32].private;
    input r2 as [u8; {FALCON512_MESSAGE_SIZE_IN_BYTES}u32].public;
    input r3 as [u8; {FALCON512_CONTEXT_SIZE_IN_BYTES}u32].public;
    input r4 as field.public;
    input r5 as merkle_proof.private;
    // The leaf of a public key is the hash of its bytes.
    hash.psd8.raw r1 into r6 as field;
{path}    assert.eq r{root} r4;
    falcon512.verify r0 r1 r2 r3 into r{is_valid};
    output r{is_valid} as boolean.public;

constructor:
    assert.eq true true;
"
    ))
    .unwrap()
}

/// Returns the leaf of `public_key` in a Merkle tree of `falcon512_verify_member.aleo`.
fn falcon512_key_leaf(public_key: &[u8]) -> Field<CurrentNetwork> {
    CurrentNetwork::hash_psd8(&byte_array(public_key).to_fields_raw().unwrap()).unwrap()
}

/// Returns the levels of the Merkle tree of `falcon512_verify_member.aleo` with `leaves`, from the leaves to the root.
fn falcon512_key_tree(leaves: Vec<Field<CurrentNetwork>>) -> Vec<Vec<Field<CurrentNetwork>>> {
    assert_eq!(leaves.len(), 1 << FALCON512_KEY_TREE_DEPTH);
    let mut levels = Vec::with_capacity(FALCON512_KEY_TREE_DEPTH + 1);
    levels.push(leaves);
    for depth in 0..FALCON512_KEY_TREE_DEPTH {
        let parents = levels[depth]
            .chunks(2)
            .map(|children| {
                let children = Plaintext::Array(
                    children.iter().map(|child| Plaintext::from(Literal::Field(*child))).collect(),
                    Default::default(),
                );
                CurrentNetwork::hash_psd4(&children.to_fields_raw().unwrap()).unwrap()
            })
            .collect();
        levels.push(parents);
    }
    levels
}

/// Returns the `merkle_proof` of the leaf at `index` in the Merkle tree with `levels`.
fn falcon512_key_proof(levels: &[Vec<Field<CurrentNetwork>>], index: usize) -> Value<CurrentNetwork> {
    let siblings =
        (0..FALCON512_KEY_TREE_DEPTH).map(|depth| levels[depth][(index >> depth) ^ 1].to_string()).collect::<Vec<_>>();
    let bits = (0..FALCON512_KEY_TREE_DEPTH).map(|depth| ((index >> depth) & 1 == 1).to_string()).collect::<Vec<_>>();
    Value::from_str(&format!("{{ siblings: [{}], leaf_index_bits: [{}] }}", siblings.join(", "), bits.join(", ")))
        .unwrap()
}

/// A registry of Falcon-512 public keys in a Merkle tree of `falcon512_verify_member.aleo`, which keeps the root after
/// each insertion.
///
/// Leaf 0 holds the Poseidon-2 hash of the name, which is not the leaf of any public key, so that the roots of
/// registries differ even when they hold the same keys, as empty registries do.
struct KeyRegistry {
    /// The name of the registry.
    name: &'static str,
    /// The hash of the name, followed by the leaves of the public keys in the order of insertion.
    leaves: Vec<Field<CurrentNetwork>>,
    /// The root after each number of insertions, starting from zero.
    roots: Vec<Field<CurrentNetwork>>,
}

impl KeyRegistry {
    /// Returns an empty registry with `name`.
    fn new(name: &'static str) -> Self {
        let tag = CurrentNetwork::hash_psd2(&byte_array(name.as_bytes()).to_fields_raw().unwrap()).unwrap();
        let mut registry = Self { name, leaves: vec![tag], roots: Vec::new() };
        registry.roots.push(registry.root(0));
        registry
    }

    /// Inserts `public_key`.
    fn insert(&mut self, public_key: &[u8]) {
        assert!(self.leaves.len() < 1 << FALCON512_KEY_TREE_DEPTH, "The registry '{}' is full", self.name);
        self.leaves.push(falcon512_key_leaf(public_key));
        self.roots.push(self.root(self.leaves.len() - 1));
    }

    /// Returns the levels of the tree after `version` insertions.
    fn levels(&self, version: usize) -> Vec<Vec<Field<CurrentNetwork>>> {
        let mut leaves = self.leaves[..=version].to_vec();
        leaves.resize(1 << FALCON512_KEY_TREE_DEPTH, Field::zero());
        falcon512_key_tree(leaves)
    }

    /// Returns the root after `version` insertions.
    fn root(&self, version: usize) -> Field<CurrentNetwork> {
        self.levels(version)[FALCON512_KEY_TREE_DEPTH][0]
    }

    /// Returns the `merkle_proof` of `public_key` against the root after `version` insertions.
    fn proof(&self, public_key: &[u8], version: usize) -> Value<CurrentNetwork> {
        let leaf = falcon512_key_leaf(public_key);
        let index = self.leaves[..=version]
            .iter()
            .position(|candidate| *candidate == leaf)
            .expect("The public key is not in the registry after that many insertions");
        falcon512_key_proof(&self.levels(version), index)
    }
}

// Tests that a function verifies a private signature with `falcon512.verify` in its circuit at `ConsensusVersion::V25`,
// and that the verified proof attests to the result for a valid and an invalid signature.
#[test]
#[ignore = "slow"]
fn test_falcon512_verify_in_function_at_v25() {
    let rng = &mut TestRng::default();
    let caller_private_key = sample_genesis_private_key();

    let v25_height = CurrentNetwork::CONSENSUS_HEIGHT(ConsensusVersion::V25).unwrap();
    let vm = sample_vm_at_height(v25_height, rng);

    let deployment = vm.deploy(&caller_private_key, &falcon512_verify_function_program(), None, 0, None, rng).unwrap();
    let block = sample_next_block(&vm, &caller_private_key, &[deployment], rng).unwrap();
    assert_eq!(block.transactions().num_accepted(), 1, "Deployment at V25 should be accepted");
    vm.add_next_block(&block).unwrap();

    let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
    let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
    let (public_key, signature) = sign_falcon512(b"falcon512_verify_function.aleo", &message, &context);
    let mut other_message = message;
    other_message[0] ^= 1;
    for (message, is_valid) in [(message, true), (other_message, false)] {
        let inputs = [byte_array(&signature), byte_array(&public_key), byte_array(&message), byte_array(&context)];
        let execution = vm
            .execute(
                &caller_private_key,
                ("falcon512_verify_function.aleo", "verify"),
                inputs.iter(),
                None,
                0,
                None,
                rng,
            )
            .unwrap();
        let expected = Plaintext::<CurrentNetwork>::from_str(&is_valid.to_string()).unwrap();
        assert!(
            matches!(execution.transitions().next().unwrap().outputs(), [Output::Public(_, Some(plaintext))] if *plaintext == expected)
        );
        let block = sample_next_block(&vm, &caller_private_key, &[execution], rng).unwrap();
        assert_eq!(block.transactions().num_accepted(), 1);
        assert_eq!(block.transactions().num_rejected(), 0);
        assert_eq!(block.aborted_transaction_ids().len(), 0);
        vm.add_next_block(&block).unwrap();
    }
}

// Tests that a function proves that a public key in a Merkle tree with a public root signed a message, without revealing
// the public key or the signature, and that it rejects a public key, a proof, or a root that does not match.
#[test]
#[ignore = "slow"]
fn test_falcon512_verify_member_in_function_at_v25() {
    let rng = &mut TestRng::default();
    let caller_private_key = sample_genesis_private_key();

    let v25_height = CurrentNetwork::CONSENSUS_HEIGHT(ConsensusVersion::V25).unwrap();
    let vm = sample_vm_at_height(v25_height, rng);

    let deployment = vm.deploy(&caller_private_key, &falcon512_verify_member_program(), None, 0, None, rng).unwrap();
    let block = sample_next_block(&vm, &caller_private_key, &[deployment], rng).unwrap();
    assert_eq!(block.transactions().num_accepted(), 1, "Deployment at V25 should be accepted");
    vm.add_next_block(&block).unwrap();

    // The tree holds the public keys of three members, and zero in its other leaves.
    let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
    let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
    let members =
        [5, 717, 1023].map(|index| (index, sign_falcon512(format!("member {index}").as_bytes(), &message, &context)));
    let mut leaves = vec![Field::zero(); 1 << FALCON512_KEY_TREE_DEPTH];
    for (index, (public_key, _)) in &members {
        leaves[*index] = falcon512_key_leaf(public_key);
    }
    let levels = falcon512_key_tree(leaves);
    let root = levels[FALCON512_KEY_TREE_DEPTH][0];

    let execute = |public_key: &[u8],
                   signature: &[u8],
                   message: &[u8],
                   root: Field<CurrentNetwork>,
                   proof: Value<CurrentNetwork>,
                   rng: &mut TestRng| {
        let inputs = [
            byte_array(signature),
            byte_array(public_key),
            byte_array(message),
            byte_array(&context),
            Value::Plaintext(Plaintext::from(Literal::Field(root))),
            proof,
        ];
        vm.execute(&caller_private_key, ("falcon512_verify_member.aleo", "verify"), inputs.iter(), None, 0, None, rng)
    };

    // The transition of a member reveals the root, but not the public key, the signature, or the proof.
    let (index, (public_key, signature)) = &members[1];
    let mut other_message = message;
    other_message[0] ^= 1;
    for (message, is_valid) in [(message, true), (other_message, false)] {
        let execution =
            execute(public_key, signature, &message, root, falcon512_key_proof(&levels, *index), rng).unwrap();
        let transition = execution.transitions().next().unwrap();
        assert!(matches!(
            transition.inputs(),
            [
                Input::Private(..),
                Input::Private(..),
                Input::Public(..),
                Input::Public(..),
                Input::Public(_, Some(Plaintext::Literal(Literal::Field(public_root), _))),
                Input::Private(..),
            ] if *public_root == root
        ));
        let expected = Plaintext::<CurrentNetwork>::from_str(&is_valid.to_string()).unwrap();
        assert!(matches!(transition.outputs(), [Output::Public(_, Some(plaintext))] if *plaintext == expected));
        let block = sample_next_block(&vm, &caller_private_key, &[execution], rng).unwrap();
        assert_eq!(block.transactions().num_accepted(), 1);
        assert_eq!(block.transactions().num_rejected(), 0);
        assert_eq!(block.aborted_transaction_ids().len(), 0);
        vm.add_next_block(&block).unwrap();
    }

    // No execution exists for a public key outside the tree, the proof of another leaf, or another root.
    let (outsider_public_key, outsider_signature) = sign_falcon512(b"outsider", &message, &context);
    for (public_key, signature, proof, root) in [
        (&outsider_public_key, &outsider_signature, falcon512_key_proof(&levels, *index), root),
        (public_key, signature, falcon512_key_proof(&levels, members[0].0), root),
        (public_key, signature, falcon512_key_proof(&levels, *index), root + Field::one()),
    ] {
        let error = execute(public_key, signature, &message, root, proof, rng).unwrap_err();
        assert!(error.to_string().contains("assert.eq"), "{error}");
    }
}

// Tests that a verifier who keeps the history of roots of several registries learns from a transition of
// `falcon512_verify_member.aleo` which registry the signer is in, but not which member signed.
#[test]
#[ignore = "slow"]
fn test_falcon512_verify_member_of_registries_at_v25() {
    let rng = &mut TestRng::default();
    let caller_private_key = sample_genesis_private_key();

    let v25_height = CurrentNetwork::CONSENSUS_HEIGHT(ConsensusVersion::V25).unwrap();
    let vm = sample_vm_at_height(v25_height, rng);

    let deployment = vm.deploy(&caller_private_key, &falcon512_verify_member_program(), None, 0, None, rng).unwrap();
    let block = sample_next_block(&vm, &caller_private_key, &[deployment], rng).unwrap();
    assert_eq!(block.transactions().num_accepted(), 1, "Deployment at V25 should be accepted");
    vm.add_next_block(&block).unwrap();

    let mut message = [0u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
    let text = b"Second opinion: benign.";
    message[..text.len()].copy_from_slice(text);
    let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
    let member_key =
        |name: &str, member: usize| sign_falcon512(format!("{name} {member}").as_bytes(), &message, &context);

    // Each registry starts empty and receives three public keys.
    let mut registries =
        ["United Airlines customer service", "US Board Certified Oncologists", "US Board Certified Ophthalmologists"]
            .map(KeyRegistry::new);
    for registry in &mut registries {
        for member in 0..3 {
            registry.insert(&member_key(registry.name, member).0);
        }
    }
    let num_roots = registries.iter().map(|registry| registry.roots.len()).sum::<usize>();
    assert_eq!(registries.iter().flat_map(|registry| &registry.roots).collect::<IndexSet<_>>().len(), num_roots);

    // The second oncologist signs, and proves its membership against the root after its insertion, which is not the
    // latest root of the registry.
    let oncologists = &registries[1];
    let (public_key, signature) = member_key(oncologists.name, 1);
    let inputs = [
        byte_array(&signature),
        byte_array(&public_key),
        byte_array(&message),
        byte_array(&context),
        Value::Plaintext(Plaintext::from(Literal::Field(oncologists.roots[2]))),
        oncologists.proof(&public_key, 2),
    ];
    let execution = vm
        .execute(&caller_private_key, ("falcon512_verify_member.aleo", "verify"), inputs.iter(), None, 0, None, rng)
        .unwrap();
    let block = sample_next_block(&vm, &caller_private_key, std::slice::from_ref(&execution), rng).unwrap();
    assert_eq!(block.transactions().num_accepted(), 1);
    vm.add_next_block(&block).unwrap();

    // The verifier finds the public root of the transition in the history of exactly one registry.
    let transition = execution.transitions().next().unwrap();
    let expected = Plaintext::<CurrentNetwork>::from_str("true").unwrap();
    assert!(matches!(transition.outputs(), [Output::Public(_, Some(plaintext))] if *plaintext == expected));
    let [.., Input::Public(_, Some(Plaintext::Literal(Literal::Field(root), _))), Input::Private(..)] =
        transition.inputs()
    else {
        panic!("The transition does not reveal the root");
    };
    let matches = registries
        .iter()
        .flat_map(|registry| {
            registry
                .roots
                .iter()
                .enumerate()
                .filter(|(_, candidate)| *candidate == root)
                .map(move |(version, _)| (registry, version))
        })
        .collect::<Vec<_>>();
    let [(registry, version)] = matches[..] else {
        panic!("The root belongs to {} registries", matches.len());
    };
    println!(
        "A member of \"{}\" signed the message: {root} is its root after {version} of {} insertions.",
        registry.name,
        registry.roots.len() - 1
    );
    assert_eq!((registry.name, version), (oncologists.name, 2));
}

// Tests that deploying a program with `falcon512.verify` is rejected before `ConsensusVersion::V25` and accepted at
// `V25`, and that its finalize scope accepts a valid signature and rejects an invalid one.
#[test]
#[ignore = "slow"]
fn test_falcon512_verify_before_and_at_v25() {
    let rng = &mut TestRng::default();
    let caller_private_key = sample_genesis_private_key();

    // Start one block before V25 so that after adding an empty block we are exactly at V25.
    let v25_height = CurrentNetwork::CONSENSUS_HEIGHT(ConsensusVersion::V25).unwrap();
    let vm = sample_vm_at_height(v25_height - 1, rng);

    let program = falcon512_verify_program();

    // Deployment before V25 should be rejected by verification.
    let deployment = vm.deploy(&caller_private_key, &program, None, 0, None, rng).unwrap();
    let error = vm.check_transaction(&deployment, None, rng).unwrap_err();
    assert!(error.to_string().contains("not allowed before `ConsensusVersion::V25`"), "{error}");

    // Advance to V25 by adding an empty block.
    let block = sample_next_block(&vm, &caller_private_key, &[], rng).unwrap();
    vm.add_next_block(&block).unwrap();
    assert_eq!(vm.block_store().current_block_height(), v25_height);

    // Deployment at V25 should succeed.
    let deployment = vm.deploy(&caller_private_key, &program, None, 0, None, rng).unwrap();
    let block = sample_next_block(&vm, &caller_private_key, &[deployment], rng).unwrap();
    assert_eq!(block.transactions().num_accepted(), 1, "Deployment at V25 should be accepted");
    assert_eq!(block.transactions().num_rejected(), 0);
    assert_eq!(block.aborted_transaction_ids().len(), 0);
    vm.add_next_block(&block).unwrap();

    // An execution with a valid signature is accepted, and one with a different message is rejected in finalize.
    let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
    let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
    let (public_key, signature) = sign_falcon512(b"falcon512_verify_test.aleo", &message, &context);
    let mut other_message = message;
    other_message[0] ^= 1;
    for (message, is_valid) in [(message, true), (other_message, false)] {
        let inputs = [byte_array(&signature), byte_array(&public_key), byte_array(&message), byte_array(&context)];
        let execution = vm
            .execute(&caller_private_key, ("falcon512_verify_test.aleo", "verify"), inputs.iter(), None, 0, None, rng)
            .unwrap();
        let block = sample_next_block(&vm, &caller_private_key, &[execution], rng).unwrap();
        assert_eq!(block.transactions().num_accepted(), usize::from(is_valid));
        assert_eq!(block.transactions().num_rejected(), usize::from(!is_valid));
        assert_eq!(block.aborted_transaction_ids().len(), 0);
        vm.add_next_block(&block).unwrap();
    }
}
