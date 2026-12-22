//! Uniform periodic 2D grids (spec/api.md, `Grid2D`). Arrays are flat with x as the first axis: the value at
//! (x_i, y_j) sits at `i * ny + j`.

use crate::{invalid, Grid, Result, C64};

#[derive(Debug, Clone)]
pub struct Grid2D {
    pub gx: Grid,
    pub gy: Grid,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Moments2D {
    pub norm: f64,
    pub mean_x: f64,
    pub sigma_x: f64,
    pub mean_y: f64,
    pub sigma_y: f64,
}

impl Grid2D {
    pub fn periodic(n: [usize; 2], length: [f64; 2], center: [f64; 2]) -> Result<Grid2D> {
        Ok(Grid2D {
            gx: Grid::periodic(n[0], length[0], center[0])?,
            gy: Grid::periodic(n[1], length[1], center[1])?,
        })
    }

    pub fn size(&self) -> usize {
        self.gx.n * self.gy.n
    }

    /// The area of one cell.
    pub fn da(&self) -> f64 {
        self.gx.dx * self.gy.dx
    }

    pub(crate) fn check(&self, name: &str, len: usize) -> Result<()> {
        if len != self.size() {
            return invalid(format!("{name} needs {} values, got {len}", self.size()));
        }
        Ok(())
    }

    /// f(x) g(y) on the grid.
    pub fn product(&self, fx: &[C64], fy: &[C64]) -> Result<Vec<C64>> {
        if fx.len() != self.gx.n || fy.len() != self.gy.n {
            return invalid(format!(
                "product needs {} and {} values",
                self.gx.n, self.gy.n
            ));
        }
        Ok(fx
            .iter()
            .flat_map(|a| fy.iter().map(move |b| a * b))
            .collect())
    }

    pub fn integrate(&self, f: &[f64]) -> Result<f64> {
        self.check("integrate", f.len())?;
        Ok(f.iter().sum::<f64>() * self.da())
    }

    pub fn norm(&self, psi: &[C64]) -> Result<f64> {
        self.check("norm", psi.len())?;
        Ok((psi.iter().map(|v| v.norm_sqr()).sum::<f64>() * self.da()).sqrt())
    }

    pub fn normalize(&self, psi: &[C64]) -> Result<Vec<C64>> {
        let nrm = self.norm(psi)?;
        if nrm == 0.0 {
            return invalid("cannot normalise a zero wavefunction");
        }
        Ok(psi.iter().map(|v| v / nrm).collect())
    }

    pub fn overlap(&self, a: &[C64], b: &[C64]) -> Result<C64> {
        self.check("overlap", a.len())?;
        self.check("overlap", b.len())?;
        Ok(a.iter().zip(b).map(|(p, q)| p.conj() * q).sum::<C64>() * self.da())
    }

    /// The densities of x and of y alone.
    pub fn marginals(&self, psi: &[C64]) -> Result<(Vec<f64>, Vec<f64>)> {
        self.check("marginals", psi.len())?;
        let mut x = vec![0.0; self.gx.n];
        let mut y = vec![0.0; self.gy.n];
        for (row, sum) in psi.chunks_exact(self.gy.n).zip(&mut x) {
            for (v, t) in row.iter().zip(&mut y) {
                let d = v.norm_sqr();
                *sum += d * self.gy.dx;
                *t += d * self.gx.dx;
            }
        }
        Ok((x, y))
    }

    pub fn moments(&self, psi: &[C64]) -> Result<Moments2D> {
        let (x, y) = self.marginals(psi)?;
        let root = |d: &[f64]| -> Vec<C64> { d.iter().map(|v| C64::new(v.sqrt(), 0.0)).collect() };
        let mx = Grid::moments_on(&self.gx.x, &root(&x), self.gx.dx)?;
        let my = Grid::moments_on(&self.gy.x, &root(&y), self.gy.dx)?;
        Ok(Moments2D {
            norm: mx.norm,
            mean_x: mx.mean,
            sigma_x: mx.sigma,
            mean_y: my.mean,
            sigma_y: my.sigma,
        })
    }
}
