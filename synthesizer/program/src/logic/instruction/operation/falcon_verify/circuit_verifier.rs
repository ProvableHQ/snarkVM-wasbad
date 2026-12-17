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

use super::{
    FALCON512_CONTEXT_SIZE_IN_BYTES,
    FALCON512_MESSAGE_SIZE_IN_BYTES,
    FALCON512_PUBLIC_KEY_SIZE_IN_BYTES,
    FALCON512_SIGNATURE_SIZE_IN_BYTES,
    Falcon512Verify,
};
use circuit::prelude::{
    Eject as _,
    FromBits as _,
    FromBoolean as _,
    Inject as _,
    One as _,
    ToBits as _,
    ToLowerBits as _,
    Zero as _,
};
use console::network::prelude::*;
use std::sync::OnceLock;

/// The Falcon modulus `q`.
const FALCON_Q: u32 = 12289;
/// The largest magnitude of a coefficient that is centered modulo `q`.
const FALCON_HALF_Q: u32 = (FALCON_Q - 1) / 2;
/// The number of bits of an integer in `[0, q)`.
const FALCON_Q_BITS: usize = 14;
/// The number of coefficients of a Falcon-512 polynomial.
const FALCON512_DEGREE: usize = 512;
/// The primitive 2048-th root of unity modulo `q` that defines the number-theoretic transform of `fn-dsa-comm`.
const FALCON_NTT_ROOT: i64 = 7;
/// The number of layers of the number-theoretic transform of a Falcon-512 polynomial.
const FALCON512_NTT_LAYERS: usize = 9;
/// The half-open ranges of layers of the number-theoretic transform that each in-circuit stage applies.
const FALCON512_NTT_STAGES: [(usize, usize); 2] = [(0, 5), (5, FALCON512_NTT_LAYERS)];
/// The header byte of a Falcon-512 signature.
const FALCON512_SIGNATURE_HEADER: u8 = 0x39;
/// The header byte of a Falcon-512 public key.
const FALCON512_PUBLIC_KEY_HEADER: u8 = 0x09;
/// The size in bytes of the nonce of a signature, which follows the header byte.
const FALCON_NONCE_SIZE_IN_BYTES: usize = 40;
/// The number of bits of the compressed `s2` of a Falcon-512 signature, which follows the nonce.
const FALCON512_COMPRESSED_SIZE_IN_BITS: usize =
    (FALCON512_SIGNATURE_SIZE_IN_BYTES - 1 - FALCON_NONCE_SIZE_IN_BYTES) * 8;
/// The number of low magnitude bits of a compressed coefficient of `s2`.
const FALCON_COMPRESSED_LOW_BITS: usize = 7;
/// The largest unary high part of the magnitude of a valid compressed coefficient of `s2`.
const FALCON_COMPRESSED_MAX_HIGH: u32 = 6;
/// The number of values of the unary high part of the magnitude of a valid compressed coefficient of `s2`.
const FALCON_COMPRESSED_HIGH_VALUES: usize = FALCON_COMPRESSED_MAX_HIGH as usize + 1;
/// The number of bits of the longest valid compressed coefficient of `s2`.
const FALCON_COMPRESSED_MAX_BITS: usize = 1 + FALCON_COMPRESSED_LOW_BITS + FALCON_COMPRESSED_HIGH_VALUES;
/// The largest magnitude of a coefficient of `s1` and `s2` in a valid signature (`B_INF` in `fn-dsa-comm`).
const FALCON_MAX_COEFFICIENT_MAGNITUDE: u32 = 840;
/// The largest low part of the magnitude of a valid compressed coefficient with the largest high part.
const FALCON_MAX_LOW_OF_LAST_HIGH: u32 =
    FALCON_MAX_COEFFICIENT_MAGNITUDE - (FALCON_COMPRESSED_MAX_HIGH << FALCON_COMPRESSED_LOW_BITS);
/// The largest squared norm of `(s1, s2)` in a valid Falcon-512 signature (`SQBETA[9]` in `fn-dsa-comm`).
const FALCON512_MAX_SQUARED_NORM: u128 = 34_034_726;
/// The number of bits of the squared norm of any `(s1, s2)` with coefficients centered modulo `q`.
const FALCON512_SQUARED_NORM_BITS: usize = 35;

// Only a compressed coefficient with the largest high part can have a magnitude above the bound, and a larger high
// part always does.
const _: () = assert!(FALCON_MAX_LOW_OF_LAST_HIGH < (1 << FALCON_COMPRESSED_LOW_BITS) - 1);
const _: () =
    assert!((FALCON_COMPRESSED_MAX_HIGH << FALCON_COMPRESSED_LOW_BITS) - 1 <= FALCON_MAX_COEFFICIENT_MAGNITUDE);
const _: () =
    assert!(((FALCON_COMPRESSED_MAX_HIGH + 1) << FALCON_COMPRESSED_LOW_BITS) > FALCON_MAX_COEFFICIENT_MAGNITUDE);
// The squared norm fits in its bits.
const _: () = assert!(
    (FALCON512_DEGREE as u128) * ((FALCON_HALF_Q as u128).pow(2) + (FALCON_MAX_COEFFICIENT_MAGNITUDE as u128).pow(2))
        < 1 << FALCON512_SQUARED_NORM_BITS
);
// An encoded public key holds a header byte and the 14-bit coefficients of `h`.
const _: () = assert!(FALCON512_PUBLIC_KEY_SIZE_IN_BYTES * 8 == 8 + FALCON512_DEGREE * FALCON_Q_BITS);
const _: () = assert!(FALCON512_COMPRESSED_SIZE_IN_BITS >= FALCON_COMPRESSED_MAX_BITS);

/// Synthesizes a Falcon-512 signature verification.
///
/// The output equals the output of `evaluate_falcon512_verification` on the same values. Where
/// `evaluate_falcon512_verification` fails because `public_key` is not a valid Falcon-512 public key, the circuit is
/// not satisfied.
///
/// Arithmetic modulo `q` is emulated with integers in the base field: polynomials are multiplied without reduction,
/// and each coefficient of `s1` is reduced once, with a range-checked quotient and remainder.
pub fn execute_falcon512_verification<A: circuit::Aleo>(
    signature: &circuit::Value<A>,
    public_key: &circuit::Value<A>,
    message: &circuit::Value<A>,
    context: &circuit::Value<A>,
) -> Result<circuit::Boolean<A>> {
    let signature = fixed_byte_array_bits(signature, "signature", FALCON512_SIGNATURE_SIZE_IN_BYTES)?;
    let public_key = fixed_byte_array_bits(public_key, "public key", FALCON512_PUBLIC_KEY_SIZE_IN_BYTES)?;
    let message = fixed_byte_array_bits(message, "message", FALCON512_MESSAGE_SIZE_IN_BYTES)?;
    let context = fixed_byte_array_bits(context, "context", FALCON512_CONTEXT_SIZE_IN_BYTES)?;

    let (header, signature) = signature.split_at(8);
    let (nonce, compressed) = signature.split_at(FALCON_NONCE_SIZE_IN_BYTES * 8);
    let has_valid_header =
        circuit::Field::from_bits_le(header).is_equal(&field_constant(FALCON512_SIGNATURE_HEADER.into()));

    let h_ntt = decode_public_key(&public_key)?;
    let c = hash_to_point(&public_key, &message, &context, nonce)?;
    let (s2, is_valid_encoding) = decode_s2(compressed)?;

    // Compute `c - s2 * h` without reduction modulo `q`.
    let s2_h = multiply_by_transformed(s2.clone(), &h_ntt)?;
    let difference = BoundedPolynomial {
        coefficients: c.coefficients.iter().zip_eq(&s2_h.coefficients).map(|(c, s2_h)| c - s2_h).collect(),
        bounds: c
            .bounds
            .iter()
            .zip_eq(&s2_h.bounds)
            .map(|(c, s2_h)| c.checked_add(*s2_h))
            .collect::<Option<_>>()
            .ok_or_else(|| anyhow!("The coefficients of 'c - s2 * h' are too large"))?,
    };

    // Each coefficient of `s1` is centered modulo `q`, and is held as `s1 + (q - 1) / 2` in `FALCON_Q_BITS` bits.
    let shifted_s1 = reduce_mod_q(&difference)?;
    let half_q = field_constant::<A>(FALCON_HALF_Q.into());

    let min_shifted = bits_le((FALCON_HALF_Q - FALCON_MAX_COEFFICIENT_MAGNITUDE - 1).into(), FALCON_Q_BITS);
    let max_shifted = bits_le((FALCON_HALF_Q + FALCON_MAX_COEFFICIENT_MAGNITUDE).into(), FALCON_Q_BITS);
    let num_short = shifted_s1.iter().fold(circuit::Field::zero(), |num_short, bits| {
        let is_short = circuit::Boolean::is_less_than_or_equal_constant(bits, &max_shifted)
            & !circuit::Boolean::is_less_than_or_equal_constant(bits, &min_shifted);
        num_short + circuit::Field::from_boolean(&is_short)
    });
    let is_s1_short = num_short.is_equal(&field_constant(FALCON512_DEGREE as i128));

    let s1_norm = shifted_s1
        .iter()
        .fold(circuit::Field::zero(), |norm, bits| norm + (circuit::Field::from_bits_le(bits) - &half_q).square());
    let s2_norm = s2.coefficients.iter().fold(circuit::Field::zero(), |norm, coefficient| norm + coefficient.square());
    // The reference verifier rejects `s2 = 0`.
    let is_s2_nonzero = !s2_norm.is_equal(&circuit::Field::zero());
    let norm_bits = (s1_norm + s2_norm).to_lower_bits_le(FALCON512_SQUARED_NORM_BITS);
    let is_norm_small = circuit::Boolean::is_less_than_or_equal_constant(
        &norm_bits,
        &bits_le(FALCON512_MAX_SQUARED_NORM, FALCON512_SQUARED_NORM_BITS),
    );

    Ok(has_valid_header & is_valid_encoding & is_s2_nonzero & is_s1_short & is_norm_small)
}

/// A polynomial whose coefficients are integers held in base field elements, with bounds on their magnitudes.
#[derive(Clone)]
struct BoundedPolynomial<A: circuit::Aleo> {
    /// The coefficients.
    coefficients: Vec<circuit::Field<A>>,
    /// The bounds on the magnitudes of the coefficients.
    bounds: Vec<u128>,
}

/// Returns the bits of `value`, if it is a one-dimensional array of exactly `length` bytes.
fn fixed_byte_array_bits<A: circuit::Aleo>(
    value: &circuit::Value<A>,
    name: &str,
    length: usize,
) -> Result<Vec<circuit::Boolean<A>>> {
    let bits = match value {
        circuit::Value::Plaintext(circuit::Plaintext::Array(elements, _)) if elements.len() == length => elements
            .iter()
            .map(|element| match element {
                circuit::Plaintext::Literal(circuit::Literal::U8(byte), _) => Some(byte.to_bits_le()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>(),
        _ => None,
    };
    match bits {
        Some(bits) => Ok(bits.concat()),
        None => bail!(
            "Instruction '{}' expects the {name} to be a {length}-byte array",
            Falcon512Verify::<A::Network>::opcode()
        ),
    }
}

/// Returns the `width` lowest little-endian bits of `value`.
fn bits_le(value: u128, width: usize) -> Vec<bool> {
    (0..width).map(|index| index < 128 && (value >> index) & 1 == 1).collect()
}

/// Returns the `width` lowest little-endian bits of `value`, as constants.
fn constant_bits<A: circuit::Aleo>(value: u128, width: usize) -> Vec<circuit::Boolean<A>> {
    bits_le(value, width).into_iter().map(circuit::Boolean::constant).collect()
}

/// Returns the `width` lowest little-endian bits of `value`, as private witnesses.
fn witness_bits<A: circuit::Aleo>(value: u128, width: usize) -> Vec<circuit::Boolean<A>> {
    bits_le(value, width).into_iter().map(|bit| circuit::Boolean::new(circuit::Mode::Private, bit)).collect()
}

/// Enforces that the integer with the little-endian `bits` is at most `max`.
fn assert_at_most<A: circuit::Aleo>(bits: &[circuit::Boolean<A>], max: u128) -> Result<()> {
    A::assert(circuit::Boolean::is_less_than_or_equal_constant(bits, &bits_le(max, bits.len())))?;
    Ok(())
}

/// Returns the integer `value` as a constant.
fn field_constant<A: circuit::Aleo>(value: i128) -> circuit::Field<A> {
    let magnitude = console::types::Field::<A::Network>::from_u128(value.unsigned_abs());
    circuit::Field::constant(if value < 0 { -magnitude } else { magnitude })
}

/// Returns the integer in `(-2^127, 2^127)` that `value` holds, if any.
fn field_to_i128<N: Network>(value: console::types::Field<N>) -> Option<i128> {
    let to_u128 = |value: console::types::Field<N>| {
        let bigint = value.to_bigint();
        let (low, high) = bigint.as_ref().split_at(2);
        high.iter().all(|limb| *limb == 0).then(|| u128::from(low[0]) | (u128::from(low[1]) << 64))
    };
    match to_u128(value).and_then(|value| i128::try_from(value).ok()) {
        Some(value) => Some(value),
        None => to_u128(-value).and_then(|value| i128::try_from(value).ok()).map(|value| -value),
    }
}

/// Returns a new private variable that is enforced to equal `value`.
///
/// Later constraints then reference one variable instead of the terms of `value`.
fn materialize<A: circuit::Aleo>(value: &circuit::Field<A>) -> Result<circuit::Field<A>> {
    let variable = circuit::Field::new(circuit::Mode::Private, value.eject_value());
    A::assert_eq(&variable, value)?;
    Ok(variable)
}

/// Packs `bits` into base field elements as `hash.psd8.raw` does.
fn pack_bits<A: circuit::Aleo>(bits: &[circuit::Boolean<A>]) -> Vec<circuit::Field<A>> {
    bits.chunks(console::types::Field::<A::Network>::size_in_data_bits()).map(circuit::Field::from_bits_le).collect()
}

/// Returns the number-theoretic transform of the polynomial `h` of `public_key`, which the key holds, and enforces
/// that `public_key` is a valid Falcon-512 public key.
fn decode_public_key<A: circuit::Aleo>(public_key: &[circuit::Boolean<A>]) -> Result<BoundedPolynomial<A>> {
    let (header, h_ntt) = public_key.split_at(8);
    A::assert_eq(circuit::Field::from_bits_le(header), field_constant::<A>(FALCON512_PUBLIC_KEY_HEADER.into()))?;
    let coefficients = h_ntt
        .chunks(FALCON_Q_BITS)
        .map(|bits| {
            assert_at_most(bits, (FALCON_Q - 1).into())?;
            Ok(circuit::Field::from_bits_le(bits))
        })
        .collect::<Result<_>>()?;
    Ok(BoundedPolynomial { coefficients, bounds: vec![(FALCON_Q - 1).into(); FALCON512_DEGREE] })
}

/// Returns the polynomial `c` that the message hashes to, as `hash_to_point` of `fn-dsa-comm` computes it.
///
/// The even coefficients are reduced modulo `q`. The odd coefficients are integer quotients by `q`, which
/// `reduce_mod_q` reduces. That reduction is only satisfiable if each even coefficient is the remainder of its
/// quotient.
fn hash_to_point<A: circuit::Aleo>(
    public_key: &[circuit::Boolean<A>],
    message: &[circuit::Boolean<A>],
    context: &[circuit::Boolean<A>],
    nonce: &[circuit::Boolean<A>],
) -> Result<BoundedPolynomial<A>> {
    let hashed_public_key = A::hash_psd8(&pack_bits(public_key));
    let mut mu_preimage = hashed_public_key.to_bits_le();
    // The message is not pre-hashed.
    mu_preimage.extend(constant_bits(0, 8));
    mu_preimage.extend(constant_bits(FALCON512_CONTEXT_SIZE_IN_BYTES as u128, 8));
    mu_preimage.extend_from_slice(context);
    mu_preimage.extend_from_slice(message);
    let mu = A::hash_psd8(&pack_bits(&mu_preimage));

    let mut seed_preimage = nonce.to_vec();
    seed_preimage.extend(mu.to_bits_le());
    let seed = A::hash_psd8(&pack_bits(&seed_preimage)).to_bits_le();

    let q = u128::from(FALCON_Q);
    let q_inverse = circuit::Field::constant(console::types::Field::<A::Network>::from_u32(FALCON_Q).inverse()?);
    let mut coefficients = Vec::with_capacity(FALCON512_DEGREE);
    let mut bounds = Vec::with_capacity(FALCON512_DEGREE);
    for counter in 0..FALCON512_DEGREE / 2 {
        let mut block_preimage = seed.clone();
        block_preimage.extend(constant_bits(counter as u128, 16));
        let block = A::hash_psd8(&pack_bits(&block_preimage)).to_bits_le();
        let low = &block[..128];
        let low_value = low.iter().rev().fold(0u128, |value, bit| (value << 1) | u128::from(bit.eject_value()));

        let remainder_bits = witness_bits::<A>(low_value % q, FALCON_Q_BITS);
        assert_at_most(&remainder_bits, q - 1)?;
        let remainder = circuit::Field::from_bits_le(&remainder_bits);
        let quotient = (circuit::Field::from_bits_le(low) - &remainder) * &q_inverse;

        coefficients.extend([remainder, quotient]);
        bounds.extend([q - 1, u128::MAX / q]);
    }
    Ok(BoundedPolynomial { coefficients, bounds })
}

/// A compressed coefficient of `s2`: its sign, the low bits of its magnitude, and the high part of its magnitude,
/// which is encoded in unary.
type CompressedCoefficient = (bool, u8, u32);

/// The decoding of the compressed `s2` of a Falcon-512 signature.
#[derive(Debug)]
struct CompressedDecoding {
    /// The coefficients before the first invalid one.
    coefficients: Vec<CompressedCoefficient>,
    /// The bits of the stream after the decoded coefficients.
    rest: Vec<bool>,
}

/// Decodes the compressed `s2` from `stream` as `comp_decode` of `fn-dsa-comm` does, where the bits past the end of
/// `stream` read as zero.
///
/// The encoding is valid if all 512 coefficients decode and all bits of `rest` are zero.
fn decode_compressed(stream: &[bool]) -> CompressedDecoding {
    let bit = |index: usize| stream.get(index).copied().unwrap_or(false);
    let mut position = 0;
    let mut coefficients = Vec::with_capacity(FALCON512_DEGREE);
    while coefficients.len() < FALCON512_DEGREE {
        let sign = bit(position);
        let low = (0..FALCON_COMPRESSED_LOW_BITS)
            .fold(0u8, |low, index| low | (u8::from(bit(position + 1 + index)) << index));
        let Some(high) = (0..=FALCON_COMPRESSED_MAX_HIGH)
            .find(|high| bit(position + 1 + FALCON_COMPRESSED_LOW_BITS + *high as usize))
        else {
            break;
        };
        let magnitude = u32::from(low) + (high << FALCON_COMPRESSED_LOW_BITS);
        if magnitude > FALCON_MAX_COEFFICIENT_MAGNITUDE || (sign && magnitude == 0) {
            break;
        }
        coefficients.push((sign, low, high));
        position += 1 + FALCON_COMPRESSED_LOW_BITS + high as usize + 1;
    }
    let rest = stream.get(position..).unwrap_or_default().to_vec();
    CompressedDecoding { coefficients, rest }
}

/// The witness of a compressed coefficient of `s2`.
struct CompressedSlot<A: circuit::Aleo> {
    /// Whether the coefficient is decoded.
    is_decoded: circuit::Boolean<A>,
    /// The sign.
    sign: circuit::Boolean<A>,
    /// The little-endian low bits of the magnitude.
    low: Vec<circuit::Boolean<A>>,
    /// The one-hot encoding of the high part of the magnitude.
    high: Vec<circuit::Boolean<A>>,
}

/// Returns `sum(bits[i] * point^i)`.
fn evaluate_bits<A: circuit::Aleo>(bits: &[circuit::Boolean<A>], point: &circuit::Field<A>) -> circuit::Field<A> {
    bits.iter().rev().fold(circuit::Field::zero(), |sum, bit| sum * point + circuit::Field::from_boolean(bit))
}

/// Returns whether `bits` does not start with a valid compressed coefficient of `s2`.
fn starts_with_invalid_coefficient<A: circuit::Aleo>(bits: &[circuit::Boolean<A>]) -> circuit::Boolean<A> {
    let sign = &bits[0];
    let low = &bits[1..1 + FALCON_COMPRESSED_LOW_BITS];
    let unary = &bits[1 + FALCON_COMPRESSED_LOW_BITS..FALCON_COMPRESSED_MAX_BITS - 1];
    let last_unary = &bits[FALCON_COMPRESSED_MAX_BITS - 1];

    let any = |bits: &[circuit::Boolean<A>]| bits.iter().fold(circuit::Boolean::constant(false), |any, bit| any | bit);
    let has_lower_high = any(unary);
    let has_no_terminator = !(&has_lower_high | last_unary);
    let has_last_high = !&has_lower_high & last_unary;
    let low_bound = bits_le(FALCON_MAX_LOW_OF_LAST_HIGH.into(), FALCON_COMPRESSED_LOW_BITS);
    let is_too_large = has_last_high & !circuit::Boolean::is_less_than_or_equal_constant(low, &low_bound);
    let is_negative_zero = sign & &!any(low) & &unary[0];
    has_no_terminator | is_too_large | is_negative_zero
}

/// Decodes the compressed `s2` of a signature from `stream`, the bits that follow the header and nonce.
///
/// Returns `s2`, and whether `stream` is a valid encoding as `comp_decode` of `fn-dsa-comm` decides.
///
/// The decoding is a witness: the coefficients before the first invalid one, and the remaining bits of the stream.
/// Evaluating the stream bits at a challenge that is hashed from the stream and the witness enforces that the
/// witness parses the stream, as the evaluations of distinct bit strings are distinct with overwhelming probability.
/// If fewer than 512 coefficients decode, the remaining bits must start with an invalid coefficient.
fn decode_s2<A: circuit::Aleo>(stream: &[circuit::Boolean<A>]) -> Result<(BoundedPolynomial<A>, circuit::Boolean<A>)> {
    let decoding = decode_compressed(&stream.iter().map(|bit| bit.eject_value()).collect::<Vec<_>>());
    let num_decoded = decoding.coefficients.len();
    let slots = (0..FALCON512_DEGREE)
        .map(|index| {
            let (sign, low, high) = decoding.coefficients.get(index).copied().unwrap_or_default();
            CompressedSlot {
                is_decoded: circuit::Boolean::new(circuit::Mode::Private, index < num_decoded),
                sign: circuit::Boolean::new(circuit::Mode::Private, sign),
                low: witness_bits(low.into(), FALCON_COMPRESSED_LOW_BITS),
                high: (0..=FALCON_COMPRESSED_MAX_HIGH)
                    .map(|value| circuit::Boolean::new(circuit::Mode::Private, value == high))
                    .collect(),
            }
        })
        .collect::<Vec<_>>();
    let rest = (0..stream.len())
        .map(|index| circuit::Boolean::new(circuit::Mode::Private, decoding.rest.get(index).copied().unwrap_or(false)))
        .collect::<Vec<_>>();

    // Each slot holds a valid compressed coefficient, and the decoded slots are a prefix.
    let low_bound = bits_le(FALCON_MAX_LOW_OF_LAST_HIGH.into(), FALCON_COMPRESSED_LOW_BITS);
    let high_unit = field_constant::<A>(1 << FALCON_COMPRESSED_LOW_BITS);
    let mut coefficients = Vec::with_capacity(FALCON512_DEGREE);
    for (index, slot) in slots.iter().enumerate() {
        let num_high =
            slot.high.iter().fold(circuit::Field::zero(), |sum, bit| sum + circuit::Field::from_boolean(bit));
        A::assert_eq(num_high, circuit::Field::<A>::one())?;
        if let Some(previous) = index.checked_sub(1).map(|previous| &slots[previous]) {
            A::enforce(|| (&slot.is_decoded, !&previous.is_decoded, circuit::Field::<A>::zero()))?;
        }
        let last_high = &slot.high[FALCON_COMPRESSED_HIGH_VALUES - 1];
        let is_low_too_large = !circuit::Boolean::is_less_than_or_equal_constant(&slot.low, &low_bound);
        A::enforce(|| (last_high, is_low_too_large, circuit::Field::<A>::zero()))?;
        let is_low_zero = !slot.low.iter().fold(circuit::Boolean::constant(false), |any, bit| any | bit);
        A::enforce(|| (&slot.sign & &slot.high[0], is_low_zero, circuit::Field::<A>::zero()))?;

        let magnitude =
            slot.high.iter().enumerate().fold(circuit::Field::from_bits_le(&slot.low), |sum, (value, bit)| {
                sum + circuit::Field::from_boolean(bit) * field_constant::<A>(value as i128) * &high_unit
            });
        let magnitude_value = magnitude.eject_value();
        let coefficient = circuit::Field::new(
            circuit::Mode::Private,
            if slot.sign.eject_value() { -magnitude_value } else { magnitude_value },
        );
        // The coefficient is `magnitude - 2 * sign * magnitude`.
        A::enforce(|| (&slot.sign, &magnitude * field_constant::<A>(-2), &coefficient - &magnitude))?;
        coefficients.push(coefficient);
    }

    let mut transcript = Vec::with_capacity(
        2 * stream.len() + FALCON512_DEGREE * (2 + FALCON_COMPRESSED_LOW_BITS + FALCON_COMPRESSED_HIGH_VALUES),
    );
    transcript.extend_from_slice(stream);
    for slot in &slots {
        transcript.push(slot.is_decoded.clone());
        transcript.push(slot.sign.clone());
        transcript.extend_from_slice(&slot.low);
        transcript.extend_from_slice(&slot.high);
    }
    transcript.extend_from_slice(&rest);
    let challenge = A::hash_psd8(&pack_bits(&transcript));
    let mut powers = Vec::with_capacity(FALCON_COMPRESSED_MAX_BITS + 1);
    powers.push(circuit::Field::one());
    for exponent in 1..=FALCON_COMPRESSED_MAX_BITS {
        let power = &powers[exponent - 1] * &challenge;
        powers.push(power);
    }

    // With the bit at position `t` weighted by `challenge^(t + 1)`, the stream is the decoded coefficients followed by
    // the remaining bits. `position` is `challenge` to the position of the next decoded coefficient.
    let stream_evaluation = evaluate_bits(stream, &challenge) * &challenge;
    let mut position = circuit::Field::one();
    let mut decoded_evaluation = circuit::Field::zero();
    for slot in &slots {
        let head = slot
            .low
            .iter()
            .enumerate()
            .fold(circuit::Field::from_boolean(&slot.sign) * &powers[1], |head, (index, bit)| {
                head + circuit::Field::from_boolean(bit) * &powers[index + 2]
            });
        let tail = slot.high.iter().enumerate().fold(circuit::Field::zero(), |tail, (value, bit)| {
            tail + circuit::Field::from_boolean(bit) * &powers[FALCON_COMPRESSED_LOW_BITS + 2 + value]
        });
        let start = circuit::Field::from_boolean(&slot.is_decoded) * &position;
        decoded_evaluation += &start * &(head + &tail);
        let next_position = circuit::Field::new(
            circuit::Mode::Private,
            position.eject_value() + start.eject_value() * (tail.eject_value() - console::types::Field::one()),
        );
        A::enforce(|| (&start, &tail - circuit::Field::one(), &next_position - &position))?;
        position = next_position;
    }
    A::enforce(|| {
        (&position * &challenge, evaluate_bits(&rest, &challenge), &stream_evaluation - &decoded_evaluation)
    })?;

    let is_complete = &slots[FALCON512_DEGREE - 1].is_decoded;
    let is_invalid_next = starts_with_invalid_coefficient(&rest[..FALCON_COMPRESSED_MAX_BITS]);
    A::enforce(|| (!is_complete, !is_invalid_next, circuit::Field::<A>::zero()))?;
    let num_rest = rest.iter().fold(circuit::Field::zero(), |sum, bit| sum + circuit::Field::from_boolean(bit));
    let is_valid = is_complete & num_rest.is_equal(&circuit::Field::zero());

    let bounds = vec![FALCON_MAX_COEFFICIENT_MAGNITUDE.into(); FALCON512_DEGREE];
    Ok((BoundedPolynomial { coefficients, bounds }, is_valid))
}

/// A linear map over the coefficients of a Falcon-512 polynomial: output `i` is the sum of `factor * input[index]`
/// over the `(index, factor)` pairs of row `i`.
type NttStage = Vec<Vec<(usize, i64)>>;

/// The negacyclic number-theoretic transform modulo `q` of Falcon-512 polynomials and its inverse, as stages of
/// linear maps with factors centered modulo `q`.
///
/// The composition of the stages equals the transform modulo `q`.
struct FalconNtt {
    /// The stages of the forward transform.
    forward: Vec<NttStage>,
    /// The stages of the inverse transform.
    inverse: Vec<NttStage>,
}

impl FalconNtt {
    /// Returns the transform.
    fn get() -> &'static Self {
        static NTT: OnceLock<FalconNtt> = OnceLock::new();
        NTT.get_or_init(Self::new)
    }

    /// Computes the transform.
    fn new() -> Self {
        let q = i64::from(FALCON_Q);
        let twiddles = ntt_twiddles();
        let inverse_twiddles = twiddles.iter().map(|twiddle| pow_mod_q(*twiddle, q - 2)).collect::<Vec<_>>();
        let degree_inverse = pow_mod_q(FALCON512_DEGREE as i64, q - 2);
        let forward = FALCON512_NTT_STAGES
            .iter()
            .map(|&(start, end)| {
                ntt_stage(|values| (start..end).for_each(|layer| forward_ntt_layer(values, layer, &twiddles)))
            })
            .collect();
        let inverse = FALCON512_NTT_STAGES
            .iter()
            .map(|&(start, end)| {
                ntt_stage(|values| {
                    (start..end).for_each(|layer| inverse_ntt_layer(values, layer, &inverse_twiddles));
                    if end == FALCON512_NTT_LAYERS {
                        values.iter_mut().for_each(|value| *value = *value * degree_inverse % q);
                    }
                })
            })
            .collect();
        Self { forward, inverse }
    }
}

/// Returns `base^exponent` modulo `q`.
fn pow_mod_q(base: i64, mut exponent: i64) -> i64 {
    let q = i64::from(FALCON_Q);
    let (mut base, mut result) = (base.rem_euclid(q), 1);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result * base % q;
        }
        base = base * base % q;
        exponent >>= 1;
    }
    result
}

/// Returns the twiddle factors `FALCON_NTT_ROOT^rev10(k)` modulo `q` for `k` in `0..512`, where `rev10` reverses
/// 10 bits, as in the table `GM` of `fn-dsa-comm`.
fn ntt_twiddles() -> Vec<i64> {
    (0..FALCON512_DEGREE)
        .map(|index| {
            let reversed = (0..=FALCON512_NTT_LAYERS).fold(0, |reversed, bit| (reversed << 1) | ((index >> bit) & 1));
            pow_mod_q(FALCON_NTT_ROOT, reversed as i64)
        })
        .collect()
}

/// Applies the Cooley-Tukey butterflies of `layer` of the forward transform to `values`, modulo `q`.
fn forward_ntt_layer(values: &mut [i64], layer: usize, twiddles: &[i64]) {
    let q = i64::from(FALCON_Q);
    let num_blocks = 1 << layer;
    let half = FALCON512_DEGREE >> (layer + 1);
    for block in 0..num_blocks {
        let twiddle = twiddles[num_blocks + block];
        for index in 2 * block * half..(2 * block + 1) * half {
            let (even, odd) = (values[index], values[index + half] * twiddle % q);
            values[index] = (even + odd) % q;
            values[index + half] = (even - odd).rem_euclid(q);
        }
    }
}

/// Applies the Gentleman-Sande butterflies of `layer` of the inverse transform to `values`, modulo `q`.
fn inverse_ntt_layer(values: &mut [i64], layer: usize, inverse_twiddles: &[i64]) {
    let q = i64::from(FALCON_Q);
    let half = 1 << layer;
    let num_blocks = FALCON512_DEGREE >> (layer + 1);
    for block in 0..num_blocks {
        let twiddle = inverse_twiddles[num_blocks + block];
        for index in 2 * block * half..(2 * block + 1) * half {
            let (even, odd) = (values[index], values[index + half]);
            values[index] = (even + odd) % q;
            values[index + half] = (even - odd).rem_euclid(q) * twiddle % q;
        }
    }
}

/// Returns the linear map that `apply` computes modulo `q`, with factors centered modulo `q`.
fn ntt_stage(apply: impl Fn(&mut [i64])) -> NttStage {
    let q = i64::from(FALCON_Q);
    let half_q = i64::from(FALCON_HALF_Q);
    let mut rows = vec![Vec::new(); FALCON512_DEGREE];
    let mut values = vec![0; FALCON512_DEGREE];
    for index in 0..FALCON512_DEGREE {
        values.fill(0);
        values[index] = 1;
        apply(&mut values);
        for (row, value) in rows.iter_mut().zip_eq(&values) {
            let factor = if *value > half_q { value - q } else { *value };
            if factor != 0 {
                row.push((index, factor));
            }
        }
    }
    rows
}

/// Applies `stage` to `polynomial`.
fn apply_ntt_stage<A: circuit::Aleo>(
    polynomial: &BoundedPolynomial<A>,
    stage: &NttStage,
) -> Result<BoundedPolynomial<A>> {
    let mut coefficients = Vec::with_capacity(FALCON512_DEGREE);
    let mut bounds = Vec::with_capacity(FALCON512_DEGREE);
    for row in stage {
        let mut coefficient = circuit::Field::zero();
        let mut bound = 0u128;
        for &(index, factor) in row {
            coefficient += &polynomial.coefficients[index] * field_constant::<A>(factor.into());
            bound = u128::from(factor.unsigned_abs())
                .checked_mul(polynomial.bounds[index])
                .and_then(|term| bound.checked_add(term))
                .ok_or_else(|| anyhow!("The coefficients of the number-theoretic transform are too large"))?;
        }
        coefficients.push(coefficient);
        bounds.push(bound);
    }
    Ok(BoundedPolynomial { coefficients, bounds })
}

/// Applies `stages` to `polynomial`, and materializes the output of each stage but the last.
fn apply_ntt_stages<A: circuit::Aleo>(
    mut polynomial: BoundedPolynomial<A>,
    stages: &[NttStage],
) -> Result<BoundedPolynomial<A>> {
    for (index, stage) in stages.iter().enumerate() {
        polynomial = apply_ntt_stage(&polynomial, stage)?;
        if index + 1 < stages.len() {
            polynomial.coefficients = polynomial.coefficients.iter().map(materialize).collect::<Result<_>>()?;
        }
    }
    Ok(polynomial)
}

/// Returns `a * b` modulo `x^512 + 1`, where `b_ntt` is the transform of `b`, with coefficients that are congruent
/// modulo `q` to the coefficients of the product but not reduced.
fn multiply_by_transformed<A: circuit::Aleo>(
    a: BoundedPolynomial<A>,
    b_ntt: &BoundedPolynomial<A>,
) -> Result<BoundedPolynomial<A>> {
    let ntt = FalconNtt::get();
    let a = apply_ntt_stages(a, &ntt.forward)?;
    let b = b_ntt;
    let product = BoundedPolynomial {
        coefficients: a.coefficients.iter().zip_eq(&b.coefficients).map(|(a, b)| a * b).collect(),
        bounds: a
            .bounds
            .iter()
            .zip_eq(&b.bounds)
            .map(|(a, b)| a.checked_mul(*b))
            .collect::<Option<_>>()
            .ok_or_else(|| anyhow!("The coefficients of the pointwise product are too large"))?,
    };
    apply_ntt_stages(product, &ntt.inverse)
}

/// Returns the bits of each coefficient of `polynomial` reduced modulo `q`, as `remainder + (q - 1) / 2` where
/// `remainder` is centered modulo `q`.
///
/// Each coefficient is enforced to equal `q * quotient + remainder`, with `quotient` and `remainder` range-checked
/// so that the equation cannot wrap around the base field modulus.
fn reduce_mod_q<A: circuit::Aleo>(polynomial: &BoundedPolynomial<A>) -> Result<Vec<Vec<circuit::Boolean<A>>>> {
    let q = i128::from(FALCON_Q);
    let half_q = i128::from(FALCON_HALF_Q);
    polynomial
        .coefficients
        .iter()
        .zip_eq(&polynomial.bounds)
        .map(|(coefficient, bound)| {
            // The magnitude of the quotient is at most `offset`, so `quotient + offset` fits in `width` bits.
            ensure!(*bound < 1 << 126, "The coefficients to reduce modulo q are too large");
            let offset = (*bound as i128 + half_q) / q;
            let width = (u128::BITS - (2 * offset as u128).leading_zeros()) as usize;

            let value = field_to_i128(coefficient.eject_value()).unwrap_or_default();
            let remainder = match value.rem_euclid(q) {
                remainder if remainder > half_q => remainder - q,
                remainder => remainder,
            };
            let shifted_quotient = value
                .checked_sub(remainder)
                .and_then(|multiple| (multiple / q).checked_add(offset))
                .and_then(|shifted_quotient| u128::try_from(shifted_quotient).ok())
                .unwrap_or_default();
            let quotient_bits = witness_bits::<A>(shifted_quotient, width);
            let shifted_remainder_bits = witness_bits::<A>((remainder + half_q) as u128, FALCON_Q_BITS);
            assert_at_most(&shifted_remainder_bits, (FALCON_Q - 1).into())?;

            let quotient = circuit::Field::from_bits_le(&quotient_bits) - field_constant(offset);
            let remainder = circuit::Field::from_bits_le(&shifted_remainder_bits) - field_constant(half_q);
            A::assert_eq(coefficient, quotient * field_constant(q) + remainder)?;
            Ok(shifted_remainder_bits)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        super::{
            evaluate_falcon512_verification,
            tests::{byte_array, sign_falcon512},
        },
        *,
    };
    use circuit::Environment as _;

    type CurrentAleo = circuit::network::AleoV0;

    /// Returns the bits of the compressed `s2` of `signature`.
    fn compressed_bits(signature: &[u8]) -> Vec<bool> {
        signature[1 + FALCON_NONCE_SIZE_IN_BYTES..]
            .iter()
            .flat_map(|byte| (0..8).map(move |index| (byte >> index) & 1 == 1))
            .collect()
    }

    /// Returns a signature with `header`, `nonce`, and the compressed `coefficients`, truncated or zero-padded to the
    /// signature size.
    fn encode_signature(header: u8, nonce: &[u8], coefficients: &[CompressedCoefficient]) -> Vec<u8> {
        let mut bits = Vec::new();
        for &(sign, low, high) in coefficients {
            bits.push(sign);
            bits.extend((0..FALCON_COMPRESSED_LOW_BITS).map(|index| (low >> index) & 1 == 1));
            bits.extend(std::iter::repeat_n(false, high as usize));
            bits.push(true);
        }
        bits.resize(FALCON512_COMPRESSED_SIZE_IN_BITS, false);
        let mut signature = Vec::with_capacity(FALCON512_SIGNATURE_SIZE_IN_BYTES);
        signature.push(header);
        signature.extend_from_slice(nonce);
        signature
            .extend(bits.chunks(8).map(|byte| byte.iter().rev().fold(0, |value, bit| (value << 1) | u8::from(*bit))));
        signature
    }

    /// Synthesizes the verification of private operands, and returns its output and whether the circuit is satisfied.
    fn execute_in_circuit(signature: &[u8], public_key: &[u8], message: &[u8], context: &[u8]) -> Result<(bool, bool)> {
        let inject = |bytes: &[u8]| circuit::Value::<CurrentAleo>::new(circuit::Mode::Private, byte_array(bytes));
        let output =
            execute_falcon512_verification(&inject(signature), &inject(public_key), &inject(message), &inject(context))
                .map(|output| (output.eject_value(), CurrentAleo::is_satisfied()));
        CurrentAleo::reset();
        output
    }

    #[test]
    fn test_ntt_multiplies_negacyclically() {
        let rng = &mut TestRng::default();
        let q = i64::from(FALCON_Q);
        let ntt = FalconNtt::get();
        let apply = |stages: &[NttStage], values: Vec<i64>| {
            stages.iter().fold(values, |values, stage| {
                stage
                    .iter()
                    .map(|row| row.iter().map(|(index, factor)| values[*index] * factor).sum::<i64>().rem_euclid(q))
                    .collect()
            })
        };

        for _ in 0..4 {
            let a = (0..FALCON512_DEGREE).map(|_| rng.random_range(0..q)).collect::<Vec<_>>();
            let b = (0..FALCON512_DEGREE).map(|_| rng.random_range(0..q)).collect::<Vec<_>>();
            let mut expected = vec![0i64; FALCON512_DEGREE];
            for (i, a) in a.iter().enumerate() {
                for (j, b) in b.iter().enumerate() {
                    match i + j < FALCON512_DEGREE {
                        true => expected[i + j] += a * b % q,
                        false => expected[i + j - FALCON512_DEGREE] -= a * b % q,
                    }
                }
            }
            let expected = expected.into_iter().map(|coefficient| coefficient.rem_euclid(q)).collect::<Vec<_>>();

            let a = apply(&ntt.forward, a);
            let b = apply(&ntt.forward, b);
            let product = apply(&ntt.inverse, a.iter().zip_eq(&b).map(|(a, b)| a * b % q).collect());
            assert_eq!(product, expected);
        }

        // Each row of a stage has at most one factor per input that its layers combine.
        for stages in [&ntt.forward, &ntt.inverse] {
            for (stage, (start, end)) in stages.iter().zip_eq(FALCON512_NTT_STAGES) {
                assert!(stage.iter().all(|row| row.len() <= 1 << (end - start)));
            }
        }
    }

    #[test]
    fn test_decode_compressed() {
        let rng = &mut TestRng::default();
        let nonce = [0u8; FALCON_NONCE_SIZE_IN_BYTES];
        let decode = |coefficients: &[CompressedCoefficient]| {
            decode_compressed(&compressed_bits(&encode_signature(FALCON512_SIGNATURE_HEADER, &nonce, coefficients)))
        };

        // Valid coefficients, including the extreme magnitudes, decode with zero padding.
        let mut coefficients = (0..FALCON512_DEGREE)
            .map(|_| {
                let low = rng.random_range(0..1u8 << FALCON_COMPRESSED_LOW_BITS);
                (low != 0 && rng.random(), low, 0)
            })
            .collect::<Vec<_>>();
        coefficients[..4].copy_from_slice(&[(true, 72, 6), (false, 72, 6), (true, 127, 5), (false, 0, 0)]);
        let decoding = decode(&coefficients);
        assert_eq!(decoding.coefficients, coefficients);
        assert!(!decoding.rest.is_empty() && decoding.rest.iter().all(|bit| !bit));

        // Decoding stops at a negative zero, a magnitude above the bound, or a high part without a terminator.
        for invalid in [(true, 0, 0), (false, 73, 6), (true, 127, 6), (false, 0, 7)] {
            let mut coefficients = coefficients.clone();
            coefficients[100] = invalid;
            assert_eq!(decode(&coefficients).coefficients, coefficients[..100]);
        }

        // Decoding stops at the first coefficient that does not fit.
        let long = vec![(false, 0, FALCON_COMPRESSED_MAX_HIGH); FALCON512_DEGREE];
        let decoding = decode(&long);
        assert_eq!(decoding.coefficients.len(), FALCON512_COMPRESSED_SIZE_IN_BITS / FALCON_COMPRESSED_MAX_BITS);
        assert_eq!(decoding.rest.len(), FALCON512_COMPRESSED_SIZE_IN_BITS % FALCON_COMPRESSED_MAX_BITS);
    }

    #[test]
    fn test_execute_matches_evaluate() -> Result<()> {
        let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
        let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
        let (public_key, signature) = sign_falcon512(b"falcon512.verify", &message, &context);
        let (other_public_key, _) = sign_falcon512(b"another key", &message, &context);

        // The test encoder reproduces the signature, which ends with padding bits.
        let nonce = &signature[1..1 + FALCON_NONCE_SIZE_IN_BYTES];
        let decoding = decode_compressed(&compressed_bits(&signature));
        assert_eq!(decoding.coefficients.len(), FALCON512_DEGREE);
        assert!(!decoding.rest.is_empty());
        assert_eq!(encode_signature(FALCON512_SIGNATURE_HEADER, nonce, &decoding.coefficients), signature);

        let flip_bit = |bytes: &[u8], index: usize, bit: usize| {
            let mut bytes = bytes.to_vec();
            bytes[index] ^= 1 << bit;
            bytes
        };
        let replace_first_coefficient = |coefficient: CompressedCoefficient| {
            let mut coefficients = decoding.coefficients.clone();
            coefficients[0] = coefficient;
            encode_signature(FALCON512_SIGNATURE_HEADER, nonce, &coefficients)
        };
        let (sign, low, high) = decoding.coefficients[0];
        let other_coefficient = if low == 0 && high == 0 { (false, 1, 0) } else { (!sign, low, high) };

        let cases = [
            ("valid", signature.clone(), public_key.clone(), message.to_vec(), context.to_vec()),
            ("header", flip_bit(&signature, 0, 0), public_key.clone(), message.to_vec(), context.to_vec()),
            ("nonce", flip_bit(&signature, 1, 0), public_key.clone(), message.to_vec(), context.to_vec()),
            ("message", signature.clone(), public_key.clone(), flip_bit(&message, 0, 0), context.to_vec()),
            ("context", signature.clone(), public_key.clone(), message.to_vec(), flip_bit(&context, 0, 0)),
            ("public key", signature.clone(), other_public_key, message.to_vec(), context.to_vec()),
            (
                "padding",
                flip_bit(&signature, FALCON512_SIGNATURE_SIZE_IN_BYTES - 1, 7),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
            (
                "s2",
                replace_first_coefficient(other_coefficient),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
            (
                "negative zero",
                replace_first_coefficient((true, 0, 0)),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
            (
                "magnitude",
                replace_first_coefficient((false, 73, 6)),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
            ("unary", replace_first_coefficient((false, 0, 7)), public_key.clone(), message.to_vec(), context.to_vec()),
            (
                "truncated",
                encode_signature(FALCON512_SIGNATURE_HEADER, nonce, &[(false, 0, 6); FALCON512_DEGREE]),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
            (
                "zero s2",
                encode_signature(FALCON512_SIGNATURE_HEADER, nonce, &[(false, 0, 0); FALCON512_DEGREE]),
                public_key.clone(),
                message.to_vec(),
                context.to_vec(),
            ),
        ];
        for (name, signature, public_key, message, context) in cases {
            let expected = evaluate_falcon512_verification(
                &byte_array(&signature),
                &byte_array(&public_key),
                &byte_array(&message),
                &byte_array(&context),
            )?;
            assert_eq!(expected, name == "valid", "{name}");
            let (output, is_satisfied) = execute_in_circuit(&signature, &public_key, &message, &context)?;
            assert!(is_satisfied, "{name}");
            assert_eq!(output, expected, "{name}");
        }
        Ok(())
    }

    #[test]
    fn test_execute_rejects_invalid_public_keys() -> Result<()> {
        let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
        let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
        let (public_key, signature) = sign_falcon512(b"falcon512.verify", &message, &context);

        let mut wrong_header = public_key.clone();
        wrong_header[0] ^= 1;
        // The first coefficient of `h` is `q`.
        let mut out_of_range = public_key.clone();
        let [q_low, q_high, ..] = FALCON_Q.to_le_bytes();
        out_of_range[1] = q_low;
        out_of_range[2] = (out_of_range[2] & 0xC0) | q_high;

        for public_key in [wrong_header, out_of_range] {
            let error = evaluate_falcon512_verification(
                &byte_array(&signature),
                &byte_array(&public_key),
                &byte_array(&message),
                &byte_array(&context),
            )
            .unwrap_err();
            assert!(error.to_string().contains("expects a valid Falcon-512 public key"), "{error}");
            let (_, is_satisfied) = execute_in_circuit(&signature, &public_key, &message, &context)?;
            assert!(!is_satisfied);
        }
        Ok(())
    }

    /// The circuit has the same shape for any private operands, which deployments synthesize with sampled values.
    #[test]
    fn test_execute_constraint_count() -> Result<()> {
        let rng = &mut TestRng::default();
        let message = [7u8; FALCON512_MESSAGE_SIZE_IN_BYTES];
        let context = [9u8; FALCON512_CONTEXT_SIZE_IN_BYTES];
        let (public_key, signature) = sign_falcon512(b"falcon512.verify", &message, &context);
        let random_signature = (0..FALCON512_SIGNATURE_SIZE_IN_BYTES).map(|_| rng.random()).collect::<Vec<u8>>();
        let random_public_key = (0..FALCON512_PUBLIC_KEY_SIZE_IN_BYTES).map(|_| rng.random()).collect::<Vec<u8>>();

        // Returns the output, the numbers of constraints, private variables, and nonzeros of the verification, and
        // whether the circuit is satisfied.
        let synthesize = |signature: &[u8], public_key: &[u8]| -> Result<(bool, [u64; 3], bool)> {
            let inject = |bytes: &[u8]| circuit::Value::<CurrentAleo>::new(circuit::Mode::Private, byte_array(bytes));
            let operands = [inject(signature), inject(public_key), inject(&message), inject(&context)];
            let (output, counts) = CurrentAleo::scope("Falcon512Verify", || -> Result<_> {
                let output = execute_falcon512_verification(&operands[0], &operands[1], &operands[2], &operands[3])?;
                let (a, b, c) = CurrentAleo::num_nonzeros_in_scope();
                let counts = [CurrentAleo::num_constraints_in_scope(), CurrentAleo::num_private_in_scope(), a + b + c];
                Ok((output.eject_value(), counts))
            })?;
            let is_satisfied = CurrentAleo::is_satisfied();
            CurrentAleo::reset();
            Ok((output, counts, is_satisfied))
        };

        let expected_counts = [393175, 388814, 3273625];
        assert_eq!(synthesize(&signature, &public_key)?, (true, expected_counts, true));
        assert_eq!(synthesize(&random_signature, &public_key)?, (false, expected_counts, true));
        let (_, counts, is_satisfied) = synthesize(&random_signature, &random_public_key)?;
        assert_eq!(counts, expected_counts);
        assert!(!is_satisfied);
        Ok(())
    }
}
