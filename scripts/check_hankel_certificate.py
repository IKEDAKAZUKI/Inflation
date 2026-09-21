#!/usr/bin/env python3
"""Reproduce every finite Hankel certificate without numerical oracles.
Source equality is an integrity gate. Only Lean proves the associated bounds.
"""
from pathlib import Path
import hashlib
import importlib.util
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def load_generator(root: Path = ROOT):
    spec = importlib.util.spec_from_file_location(
        'hankel_certificate_generator', root / 'scripts/generate_hankel_certificate.py')
    if spec is None or spec.loader is None:
        raise ValueError('Unable to load the Hankel certificate generator')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generated_sources(root: Path = ROOT) -> dict[str, bytes]:
    generator = load_generator(root)
    with tempfile.TemporaryDirectory(prefix='inflation-hankel-proof-') as tmp:
        directory = Path(tmp)
        generator.generate_all(directory)
        return {f'Mukanov/QSI/{name}.lean':
                (directory / f'Mukanov/QSI/{name}.lean').read_bytes()
                for name in generator.GENERATED_MODULES}


def validate(expected: dict[str, bytes], actual: dict[str, bytes]) -> None:
    if not expected or expected.keys() != actual.keys():
        raise ValueError('Hankel certificate file set mismatch')
    for name, content in expected.items():
        if not content or content != actual[name]:
            raise ValueError(f'Hankel proof source differs from generator: {name}')


def verify(root: Path = ROOT) -> dict[str, str]:
    expected = generated_sources(root)
    actual = {name: (root / name).read_bytes() for name in expected}
    validate(expected, actual)
    result = {name: hashlib.sha256(data).hexdigest() for name, data in actual.items()}
    print(f'canonical Hankel certificate sources reproduced: {len(result)} modules')
    return result


if __name__ == '__main__':
    verify()
