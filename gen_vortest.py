from fractions import Fraction
import sys

sys.set_int_max_str_digits(25000)

S_VAL = 10 ** 10030
STEP = 10

def term_lo_z(S: int, m: int, k: int) -> int:
    den = (2 * k + 1) * (m ** (2 * k + 1))
    return S // den if k % 2 == 0 else -((S + den - 1) // den)

def term_hi_z(S: int, m: int, k: int) -> int:
    den = (2 * k + 1) * (m ** (2 * k + 1))
    return (S + den - 1) // den if k % 2 == 0 else -(S // den)

def verify_term_rounding(S: int, m: int, k: int) -> None:
    den = (2 * k + 1) * (m ** (2 * k + 1))
    exact = Fraction((-1) ** k, den)
    lo_val = term_lo_z(S, m, k)
    hi_val = term_hi_z(S, m, k)
    assert Fraction(lo_val, S) <= exact <= Fraction(hi_val, S)
    assert hi_val - lo_val in (0, 1)

def block_lo_z(S: int, m: int, offset: int, count: int) -> int:
    acc = 0
    for j in range(count):
        k = offset + j
        verify_term_rounding(S, m, k)
        acc += term_lo_z(S, m, k)
    return acc
def generate_vortest() -> None:
    v_single = term_lo_z(S_VAL, 5, 0)
    v0 = block_lo_z(S_VAL, 5, 0, STEP)

    lines = [
        "import FestkommaRundung",
        "",
        "namespace ZertifikatVortest",
        "",
        "open FestkommaRundung",
        "",
        "def S_val : ℤ := (10 : ℤ) ^ 10030",
        "",
        "lemma S_val_eq_pow : S_val = (10 : ℤ) ^ 10030 := by rfl",
        "",
        "def blockLoZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ",
        "  | 0, acc => acc",
        "  | k + 1, acc => blockLoZ S m offset k (acc + termLoZ S m (offset + k))",
        "",
        f"def v_single : ℤ := {v_single}",
        f"def v0 : ℤ := {v0}",
        "",
        "#check blockLoZ",
        "#check termLoZ",
        "#check S_val",
        "#check v_single",
        "#check v0",
        "",
        "example :",
        "    termLoZ S_val 5 0 = S_val / 5 := by",
        "  rfl",
        "",
        "lemma S_val_div5_factor :",
        "    S_val = 5 * (2 * (10 : ℤ) ^ 10029) := by",
        "  unfold S_val",
        "  rw [show (10030 : ℕ) = 10029 + 1 from rfl, pow_succ']",
        "  ring",
        "",
        "lemma single_symbolic :",
        "    termLoZ S_val 5 0 = 2 * (10 : ℤ) ^ 10029 := by",
        "  change S_val / 5 = 2 * (10 : ℤ) ^ 10029",
        "  rw [S_val_div5_factor]",
        "  simp",
        "",
        "theorem c_single : termLoZ S_val 5 0 = v_single := by",
        "  rw [single_symbolic]",
        "  unfold v_single",
        "  norm_num",
        "",
        "theorem c_v0 : blockLoZ S_val 5 0 10 0 = v0 := by",
        "  set_option maxRecDepth 2048 in",
        "    norm_num [blockLoZ, termLoZ, S_val, v0]",
        "",
        "#print axioms S_val_eq_pow",
        "#print axioms single_symbolic",
        "#print axioms c_single",
        "#print axioms c_v0",
        "",
        "end ZertifikatVortest",
        "",
    ]
    with open("ZertifikatVortest.lean", "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

if __name__ == "__main__":
    generate_vortest()
