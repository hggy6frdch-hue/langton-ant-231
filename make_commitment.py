#!/usr/bin/env python3
"""Print SHA-256 and SHA-512 digests of a secret read from standard input.

The secret is never taken from a command-line argument, because arguments can
appear in shell history and process listings. Feed the exact secret bytes on
standard input from an offline source. One trailing newline (LF or CRLF) is
removed so that a text file with a final newline hashes as expected; all other
bytes are preserved exactly.

Example, using a file that must stay offline and must never be committed:
    python3 make_commitment.py < secret.txt

Do not type the secret interactively in a recorded terminal session.
"""

import hashlib
import sys


def main() -> int:
    data = sys.stdin.buffer.read()
    if data.endswith(b"\r\n"):
        data = data[:-2]
    elif data.endswith(b"\n"):
        data = data[:-1]
    if not data:
        print("error: empty secret on standard input", file=sys.stderr)
        return 2
    print("Cryptographic Authorship Proof (SHA-256): " + hashlib.sha256(data).hexdigest())
    print("Cryptographic Authorship Proof (SHA-512): " + hashlib.sha512(data).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
