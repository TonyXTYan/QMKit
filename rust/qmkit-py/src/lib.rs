//! Python bindings for QMKit's Rust track: the extension module `qmkit_rs._qmkit_rs`.
//!
//! One function, `call(op, data)`, runs the same ops the wasm build exports (`qmkit-wasm`, documented in its
//! `src/lib.rs`) on little-endian `f64` bytes and returns little-endian `f64` bytes. The Python package
//! `qmkit_rs` (in `python/qmkit_rs/`) wraps it in the API of the Python track, with NumPy arrays, so the two
//! hosts of the Rust track run identical code and one Python test suite runs on both Python tracks.
#![forbid(unsafe_code)]

use pyo3::exceptions::{PyRuntimeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyBytes;

/// Run op `op` on the doubles in `data` (little-endian bytes) and return the result as little-endian bytes.
/// Invalid input raises ValueError with the core's message.
#[pyfunction]
fn call<'py>(py: Python<'py>, op: u32, data: &[u8]) -> PyResult<Bound<'py, PyBytes>> {
    if data.len() % 8 != 0 {
        return Err(PyValueError::new_err("data must be whole doubles"));
    }
    let input: Vec<f64> = data
        .chunks_exact(8)
        .map(|c| f64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]))
        .collect();
    match qmkit_wasm::dispatch(op, &input) {
        Some(Ok(out)) => {
            let bytes: Vec<u8> = out.iter().flat_map(|v| v.to_le_bytes()).collect();
            Ok(PyBytes::new(py, &bytes))
        }
        Some(Err(e)) => Err(PyValueError::new_err(e.0)),
        None => Err(PyRuntimeError::new_err(format!("unknown op {op}"))),
    }
}

/// The extension module behind the `qmkit_rs` package. Import `qmkit_rs` instead.
#[pymodule]
fn _qmkit_rs(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;
    m.add("ABI_VERSION", qmkit_wasm::ABI_VERSION)?;
    m.add_function(wrap_pyfunction!(call, m)?)?;
    Ok(())
}
