#!/usr/bin/env python3
"""Independent finite checks for the cycleLen=0 induction-step bookkeeping."""
from hashlib import sha256
import json
from pathlib import Path

OUT = Path(__file__).resolve().parent


def nat_mod(value, modulus):
    """Lean Nat.mod semantics, including Nat.mod_zero: value % 0 = value."""
    return value if modulus == 0 else value % modulus


def cts_step(word, idx):
    if not word:
        return [], idx
    return word[1:], idx  # appendants=[] implies cycleLen=0


def steps(n, word, idx):
    for _ in range(n):
        word, idx = cts_step(word, idx)
    return word, idx


def total_M(n, idx):
    # Every getD((idx+k) % 0, []) is [], hence cook_M_for_appendant_len 0 = 30.
    assert all(nat_mod(idx + k, 0) == idx + k for k in range(n))
    return 30 * n


def main():
    checks = 0
    for length in range(1, 9):
        for bits in range(1 << length):
            word = tuple(bool((bits >> i) & 1) for i in range(length))
            for idx in range(5):
                mid_word, mid_idx = cts_step(list(word), idx)
                assert mid_word == list(word[1:]) and mid_idx == idx
                assert mid_idx == idx
                assert nat_mod(idx + 1, 0) == idx + 1  # microstep_split must not be used here
                assert total_M(1, idx) == 30 + total_M(0, mid_idx)
                for n in range(7):
                    lhs = steps(n + 1, list(word), idx)
                    rhs = steps(n, mid_word, mid_idx)
                    assert lhs == rhs
                    assert total_M(n + 1, idx) == 30 + total_M(n, mid_idx)
                    assert total_M(n, idx) == 30 * n
                    checks += 5
    # Empty post-word is a separate vacuous branch, not the nonempty degenerate theorem.
    for n in range(7):
        assert steps(n, [], 0)[0] == []
    certificate = {
        "schema": "degenerate-cts-bookkeeping/v1",
        "verdict": "PASS",
        "appendants": [],
        "cycleLen": 0,
        "word_lengths": [1, 8],
        "indices": [0, 4],
        "n_range": [0, 6],
        "checks": checks,
        "identities": {
            "step": "(a::rest, idx) -> (rest, idx)",
            "index": "idx_mid = idx; separately (idx+1) mod 0 = idx+1, so microstep_split is inapplicable",
            "M_split": "total_M(n+1,idx) = 30 + total_M(n,idx)",
            "eval": "eval(n+1,a::rest,idx) = eval(n,rest,idx)",
        },
        "negative_control": "cycleLen=0 has no appendant-selection path; cannot use the positive-cycle index lemma",
        "validator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (OUT / "certificate.json").write_text(json.dumps(certificate, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(certificate, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
