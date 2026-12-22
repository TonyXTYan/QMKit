//! Jumping onto a quantum particle: quantum reference frames for positions (spec/api.md, `frames`).

use crate::{invalid, Result, C64};

fn side(psi: &[C64]) -> Result<usize> {
    let n = (psi.len() as f64).sqrt().round() as usize;
    if n * n != psi.len() || n < 2 || n % 2 != 0 {
        return invalid(format!(
            "psi must be square with an even side, got {} values",
            psi.len()
        ));
    }
    Ok(n)
}

pub fn change(psi: &[C64]) -> Result<Vec<C64>> {
    let n = side(psi)?;
    // ψ(x_a = −c, x_b = b − c), with x_i = (i − n/2) dx.
    let from = |b: usize, c: usize| psi[(n - c) % n * n + (b + n / 2 + n - c) % n];
    Ok((0..n * n).map(|q| from(q / n, q % n)).collect())
}

pub fn purity(psi: &[C64]) -> Result<f64> {
    let n = side(psi)?;
    let rows: Vec<&[C64]> = psi.chunks_exact(n).collect();
    let (mut total, mut sum) = (0.0, 0.0);
    for (i, a) in rows.iter().enumerate() {
        for (k, b) in rows[..=i].iter().enumerate() {
            let v: C64 = a.iter().zip(*b).map(|(p, q)| p * q.conj()).sum();
            if i == k {
                total += v.re;
            }
            sum += if i == k { 1.0 } else { 2.0 } * v.norm_sqr();
        }
    }
    if total == 0.0 {
        return invalid("the zero state has no purity");
    }
    Ok(sum / (total * total))
}
