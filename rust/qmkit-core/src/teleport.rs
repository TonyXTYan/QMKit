//! Sending a qubit's state, or that of many, with a shared pair and two bits for each (spec/api.md, `teleport`).

use crate::{invalid, Result, C64};

/// What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS: [[f64; 3]; 4] = [
    [1.0, 1.0, 1.0],
    [-1.0, -1.0, 1.0],
    [1.0, -1.0, -1.0],
    [-1.0, 1.0, -1.0],
];
/// How the two of |00⟩ + |11⟩ come out along x, y and z.
const ALIKE: [f64; 3] = [1.0, -1.0, 1.0];

fn check(v: [f64; 3], quality: f64) -> Result<()> {
    if !(v.iter().map(|x| x * x).sum::<f64>() <= 1.0 + 1e-9) {
        return invalid("a state is an arrow of three numbers, no longer than 1");
    }
    if !(0.0..=1.0).contains(&quality) {
        return invalid(format!("quality must lie in [0, 1], got {quality}"));
    }
    Ok(())
}

pub fn arrows(v: [f64; 3], quality: f64) -> Result<[[f64; 3]; 4]> {
    check(v, quality)?;
    Ok(TURNS.map(|turn| [0, 1, 2].map(|i| quality * turn[i] * v[i])))
}

pub fn fix(v: [f64; 3], answer: i64) -> Result<[f64; 3]> {
    check(v, 1.0)?;
    if !(0..4).contains(&answer) {
        return invalid(format!("answer must be 0, 1, 2 or 3, got {answer}"));
    }
    let turn = TURNS[answer as usize];
    Ok([0, 1, 2].map(|i| turn[i] * v[i]))
}

pub fn fidelity(quality: f64) -> Result<f64> {
    check([0.0; 3], quality)?;
    Ok((1.0 + quality) / 2.0)
}

pub fn intact(quality: f64, qubits: i64) -> Result<f64> {
    check([0.0; 3], quality)?;
    if qubits < 1 {
        return invalid(format!(
            "qubits must be a whole number from 1, got {qubits}"
        ));
    }
    Ok(((1.0 + 3.0 * quality) / 4.0).powf(qubits as f64))
}

/// Every qubit's half turn at once: the answers 2 and 3 flip its digit in the number of the place, 1 and 3 change the sign where it is 1.
pub fn register(psi: &[C64], answers: &[i64]) -> Result<Vec<C64>> {
    if answers.is_empty() || !answers.iter().all(|a| (0..4).contains(a)) {
        return invalid("answers must be a list of 0, 1, 2 or 3, one for each qubit");
    }
    let (n, count) = (psi.len(), answers.len());
    if count >= usize::BITS as usize || n != 1 << count {
        return invalid(format!(
            "psi must hold 2^{count} amplitudes for {count} answers, got {n}"
        ));
    }
    let digits = |of: fn(i64) -> bool| {
        answers
            .iter()
            .fold(0usize, |all, &a| 2 * all + usize::from(of(a)))
    };
    let (flip, sign) = (digits(|a| a > 1), digits(|a| a % 2 == 1));
    let turns = answers.iter().filter(|&&a| a == 3).count();
    let whole = [
        C64::new(1.0, 0.0),
        C64::new(0.0, -1.0),
        C64::new(-1.0, 0.0),
        C64::new(0.0, 1.0),
    ][turns % 4]; // −i for each half turn about y
    Ok((0..n)
        .map(|i| {
            let there = whole * psi[i ^ flip];
            if (i & sign).count_ones() % 2 == 1 {
                -there
            } else {
                there
            }
        })
        .collect())
}

pub fn swap(first: f64, second: f64) -> Result<[[f64; 3]; 4]> {
    check([0.0; 3], first)?;
    check([0.0; 3], second)?;
    Ok(TURNS.map(|turn| [0, 1, 2].map(|i| first * second * turn[i] * ALIKE[i])))
}
