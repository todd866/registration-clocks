"""Verify an existing PhysioNet data directory or fetch the 75 listed files on request."""
import argparse
import hashlib
from pathlib import Path
from urllib.request import urlopen

root = Path(__file__).resolve().parents[1]
base = "https://physionet.org/files/meditation/1.0.0/data/"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fetch", action="store_true", help="download missing files from PhysioNet")
parser.add_argument("--directory", type=Path, default=root / "data")
args = parser.parse_args()
manifest = (root / "scripts" / "chi.sha256").read_text().splitlines()
for row in manifest:
    digest, rel = row.split()
    dest = args.directory / rel
    if not dest.is_file():
        if not args.fetch:
            raise SystemExit(f"Missing {rel}. See docs/methods.md for data instructions.")
        with urlopen(base + rel, timeout=45) as rsp:
            body = rsp.read()
        if hashlib.sha256(body).hexdigest() != digest:
            raise SystemExit(f"Downloaded file failed checksum for {rel}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body)
    if hashlib.sha256(dest.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch for {rel}")
print(f"{len(manifest)} files verified against PhysioNet v1.0.0")
