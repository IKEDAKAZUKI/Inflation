#!/usr/bin/env python3
"""Verify deterministic reproduction of the Lean rational box certificate.
This is a source-integrity guard. Numerical truth is checked separately by Lean.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import hashlib
import importlib.util
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = Path("Mukanov/QSI/BoundaryBenchmark.lean")


def validate(expected: bytes, actual: bytes) -> None:
    if not expected or not actual:
        raise ValueError("Empty boundary certificate")
    if actual != expected:
        raise ValueError("Boundary certificate differs from deterministic rational generator")


def generated_bytes(root: Path = ROOT) -> bytes:
    script = root / "scripts/generate_boundary_certificate.py"
    spec = importlib.util.spec_from_file_location("boundary_certificate_generator", script)
    if spec is None or spec.loader is None:
        raise ValueError("Cannot load boundary certificate generator")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with tempfile.TemporaryDirectory(prefix="inflation-boundary-certificate-") as directory:
        output = Path(directory) / "BoundaryBenchmark.lean"
        with redirect_stdout(StringIO()):
            module.generate(output)
        return output.read_bytes()


def verify(root: Path = ROOT) -> str:
    expected = generated_bytes(root)
    actual = (root / TARGET).read_bytes()
    validate(expected, actual)
    digest = hashlib.sha256(actual).hexdigest()
    print(f"rational boundary certificate source reproduced: SHA256={digest}")
    return digest


if __name__ == "__main__":
    verify()
