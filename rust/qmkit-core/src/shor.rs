//! Shor's algorithm for small numbers: the register after the Fourier transform, and the arithmetic round it
//! (spec/api.md, `shor`).

use std::f64::consts::PI;

use crate::{count_of, invalid, Result, C64};

/// As in the browser, where products of two readings must stay exact in a double.
pub const MOST_QUBITS: i64 = 26;

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn moduli(base: i64, modulus: i64) -> Result<()> {
    count_of("modulus", modulus, 2, 1 << (MOST_QUBITS / 2))?;
    count_of("base", base, 1, i64::MAX)
}

pub fn power(base: i64, exponent: i64, modulus: i64) -> Result<i64> {
    moduli(base, modulus)?;
    count_of("exponent", exponent, 0, i64::MAX)?;
    let (mut out, mut b, mut e) = (1 % modulus, base % modulus, exponent);
    while e > 0 {
        if e % 2 == 1 {
            out = out * b % modulus;
        }
        b = b * b % modulus;
        e /= 2;
    }
    Ok(out)
}

pub fn order(base: i64, modulus: i64) -> Result<i64> {
    moduli(base, modulus)?;
    if gcd(base, modulus) != 1 {
        return invalid(format!(
            "{base} and {modulus} share a factor, so no power of one is 1 modulo the other"
        ));
    }
    let b = base % modulus;
    let (mut r, mut v) = (1, b);
    while v != 1 {
        v = v * b % modulus;
        r += 1;
    }
    Ok(r)
}

pub fn qubits(modulus: i64) -> Result<i64> {
    moduli(1, modulus)?;
    let mut t = 1;
    while 1i64 << t < modulus * modulus {
        t += 1;
    }
    Ok(t)
}

#[derive(Debug, Clone, Copy)]
pub struct Register {
    pub period: i64,
    pub qubits: i64,
    pub size: i64,
}

impl Register {
    pub fn new(period: i64, qubits: i64) -> Result<Register> {
        count_of("qubits", qubits, 1, MOST_QUBITS)?;
        let size = 1i64 << qubits;
        count_of("period", period, 1, size)?;
        Ok(Register {
            period,
            qubits,
            size,
        })
    }

    pub fn teeth(&self, offset: i64) -> Result<i64> {
        count_of("offset", offset, 0, self.period - 1)?;
        Ok((self.size - offset + self.period - 1) / self.period)
    }

    /// Σ e^{2πi·j·y/size} over so many teeth: its size with a sign, and the phase that goes with it.
    fn sum(&self, reading: i64, teeth: i64) -> (f64, f64) {
        let y = self.period * reading % self.size;
        if y == 0 {
            return (teeth as f64, 0.0);
        }
        let turn = |n: i64| PI * (n * y % (2 * self.size)) as f64 / self.size as f64;
        (turn(teeth).sin() / turn(1).sin(), turn(teeth - 1))
    }

    /// `teeth` of 0 stands for all of them.
    pub fn amplitude(&self, reading: i64, offset: i64, teeth: i64) -> Result<C64> {
        count_of("reading", reading, 0, self.size - 1)?;
        let all = self.teeth(offset)?;
        let n = if teeth == 0 { all } else { teeth };
        count_of("teeth", n, 1, all)?;
        let (size, phase) = self.sum(reading, n);
        let from = 2.0 * PI * (offset * reading % self.size) as f64 / self.size as f64;
        Ok(C64::from_polar(1.0, phase + from) * size / ((self.size * n) as f64).sqrt())
    }

    pub fn probability(&self, reading: i64) -> Result<f64> {
        count_of("reading", reading, 0, self.size - 1)?;
        let few = self.size / self.period;
        let longer = self.size - few * self.period; // so many offsets have one tooth more
        let long = self.sum(reading, few + 1).0;
        let short = self.sum(reading, few).0;
        let total = longer as f64 * long.powi(2) + (self.period - longer) as f64 * short.powi(2);
        Ok(total / (self.size as f64).powi(2))
    }

    pub fn probabilities(&self) -> Result<Vec<f64>> {
        (0..self.size).map(|c| self.probability(c)).collect()
    }
}

pub fn convergents(reading: i64, qubits: i64, modulus: i64) -> Result<Vec<[i64; 2]>> {
    count_of("qubits", qubits, 1, MOST_QUBITS)?;
    moduli(1, modulus)?;
    let size = 1i64 << qubits;
    count_of("reading", reading, 0, size - 1)?;
    let mut out = Vec::new();
    let (mut before, mut last) = ([0, 1], [1, 0]);
    let (mut a, mut b) = (reading, size);
    while b != 0 {
        let n = a / b;
        (before, last) = (last, [n * last[0] + before[0], n * last[1] + before[1]]);
        (a, b) = (b, a - n * b);
        if last[1] >= modulus {
            break;
        }
        out.push(last);
    }
    Ok(out)
}

/// 0 where no convergent is a period.
pub fn period(reading: i64, qubits: i64, base: i64, modulus: i64) -> Result<i64> {
    moduli(base, modulus)?;
    for [_, q] in convergents(reading, qubits, modulus)? {
        if power(base, q, modulus)? == 1 {
            return Ok(q);
        }
    }
    Ok(0)
}

pub fn factors(base: i64, period: i64, modulus: i64) -> Result<Option<[i64; 2]>> {
    moduli(base, modulus)?;
    count_of("period", period, 0, i64::MAX)?;
    if period == 0 || period % 2 == 1 {
        return Ok(None);
    }
    let half = power(base, period / 2, modulus)?;
    for v in [half - 1, half + 1] {
        let f = gcd(v, modulus);
        if f > 1 && f < modulus {
            return Ok(Some([f.min(modulus / f), f.max(modulus / f)]));
        }
    }
    Ok(None)
}

pub fn chance(base: i64, modulus: i64, qubits: i64) -> Result<f64> {
    let register = Register::new(order(base, modulus)?, qubits)?;
    let mut sum = 0.0;
    for reading in 0..register.size {
        let p = register.probability(reading)?;
        if p > 1e-15 && factors(base, period(reading, qubits, base, modulus)?, modulus)?.is_some() {
            sum += p;
        }
    }
    Ok(sum)
}
