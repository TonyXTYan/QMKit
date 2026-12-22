//! Sending a qubit's state with a shared pair and two bits (spec/api.md, `teleport`).

use crate::{invalid, Result};

/// What each of Alice's four answers has done to Bob's arrow: nothing, or half a turn about z, x or y.
const TURNS: [[f64; 3]; 4] = [
    [1.0, 1.0, 1.0],
    [-1.0, -1.0, 1.0],
    [1.0, -1.0, -1.0],
    [-1.0, 1.0, -1.0],
];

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
