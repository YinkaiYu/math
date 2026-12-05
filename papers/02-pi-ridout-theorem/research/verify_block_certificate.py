"""Check the fifteen-block certificate in Section 5 of the paper using integers."""
from itertools import product

CERTIFICATES = {
    ("000",): (-1, 1),
    ("01010",): (-1, 0, 1),
    ("0010010", "0110110"): (-1, 0, 0, 1),
    ("0011001",): (-1, 1, -1, 1),
    ("00101101001", "01001011010"): (-1, 1, 0, 0, -1, 1),
    ("0010110010110", "0011010011010", "0100110100110"): (-1, 0, 0, 0, 0, 0, 1),
}
EXPECTED = [1, 2, 4, 6, 10, 14, 20, 20, 22, 24, 30, 24, 24, 16, 8, 0]


def verify():
    forbidden = set()
    for words, coefficients in CERTIFICATES.items():
        degree = len(coefficients) - 1
        assert sum(coefficients) == 0 and coefficients[-1] != 0
        for word in words:
            assert len(word) == 2 * degree + 1
            complement = word.translate(str.maketrans("01", "10"))
            for candidate in (word, complement):
                for text, coeff in ((candidate, coefficients), (candidate[::-1], coefficients[::-1])):
                    for start in range(degree + 1):
                        assert sum(c * int(text[start + j]) for j, c in enumerate(coeff)) == 0
                    forbidden.add(text)
    words = {""}
    counts = [1]
    for _ in range(15):
        words = {w + c for w in words for c in "01" if not any((w + c).endswith(f) for f in forbidden)}
        counts.append(len(words))
    assert counts == EXPECTED
    assert all(any(f in "".join(s) for f in forbidden) for s in product("01", repeat=15))
    print(f"{len(forbidden)} forbidden words checked. All 32768 length-15 strings are covered.")
    print("Survivors by length:", counts)


if __name__ == "__main__":
    verify()
