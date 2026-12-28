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

def block_hi_z(S: int, m: int, offset: int, count: int) -> int:
    acc = 0
    for j in range(count):
        k = offset + j
        verify_term_rounding(S, m, k)
        acc += term_hi_z(S, m, k)
    return acc

def generate_vortest() -> None:
    v0 = block_lo_z(S_VAL, 5, 0, STEP)
    v1 = block_lo_z(S_VAL, 5, 10, STEP)
    v2 = block_lo_z(S_VAL, 5, 20, STEP)
    h0 = block_hi_z(S_VAL, 239, 0, STEP)
    h1 = block_hi_z(S_VAL, 239, 10, STEP)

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
        "def blockHiZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ",
        "  | 0, acc => acc",
        "  | k + 1, acc => blockHiZ S m offset k (acc + termHiZ S m (offset + k))",
        "",
        "lemma blockLoZ_acc (S : ℤ) (m offset k : ℕ) (acc : ℤ) :",
        "    blockLoZ S m offset k acc = acc + blockLoZ S m offset k 0 := by",
        "  induction k generalizing acc with",
        "  | zero => simp [blockLoZ]",
        "  | succ k ih =>",
        "    simp only [blockLoZ, zero_add]",
        "    rw [ih (acc + termLoZ S m (offset + k)), ih (termLoZ S m (offset + k))]",
        "    ring",
        "",
        "lemma blockHiZ_acc (S : ℤ) (m offset k : ℕ) (acc : ℤ) :",
        "    blockHiZ S m offset k acc = acc + blockHiZ S m offset k 0 := by",
        "  induction k generalizing acc with",
        "  | zero => simp [blockHiZ]",
        "  | succ k ih =>",
        "    simp only [blockHiZ, zero_add]",
        "    rw [ih (acc + termHiZ S m (offset + k)), ih (termHiZ S m (offset + k))]",
        "    ring",
        "",
        "lemma sumLoZ_split (S : ℤ) (m a b : ℕ) (acc : ℤ) :",
        "    sumLoZ S m (a + b) acc = sumLoZ S m a (blockLoZ S m a b acc) := by",
        "  induction b generalizing acc with",
        "  | zero => simp [blockLoZ]",
        "  | succ b ih =>",
        "    rw [Nat.add_succ]",
        "    simp only [sumLoZ, blockLoZ]",
        "    exact ih (acc + termLoZ S m (a + b))",
        "",
        "lemma sumHiZ_split (S : ℤ) (m a b : ℕ) (acc : ℤ) :",
        "    sumHiZ S m (a + b) acc = sumHiZ S m a (blockHiZ S m a b acc) := by",
        "  induction b generalizing acc with",
        "  | zero => simp [blockHiZ]",
        "  | succ b ih =>",
        "    rw [Nat.add_succ]",
        "    simp only [sumHiZ, blockHiZ]",
        "    exact ih (acc + termHiZ S m (a + b))",
        "",
        "lemma sumLoZ_acc (S : ℤ) (m a : ℕ) (z : ℤ) :",
        "    sumLoZ S m a z = z + sumLoZ S m a 0 := by",
        "  induction a generalizing z with",
        "  | zero => simp [sumLoZ]",
        "  | succ a ih =>",
        "    simp only [sumLoZ, zero_add]",
        "    rw [ih (z + termLoZ S m a), ih (termLoZ S m a)]",
        "    ring",
        "",
        "lemma sumHiZ_acc (S : ℤ) (m a : ℕ) (z : ℤ) :",
        "    sumHiZ S m a z = z + sumHiZ S m a 0 := by",
        "  induction a generalizing z with",
        "  | zero => simp [sumHiZ]",
        "  | succ a ih =>",
        "    simp only [sumHiZ, zero_add]",
        "    rw [ih (z + termHiZ S m a), ih (termHiZ S m a)]",
        "    ring",
        "",
        "lemma sumLoZ_step_add (S : ℤ) (m a b : ℕ) :",
        "    sumLoZ S m (a + b) 0 = sumLoZ S m a 0 + blockLoZ S m a b 0 := by",
        "  rw [sumLoZ_split, blockLoZ_acc, zero_add, sumLoZ_acc]",
        "  ring",
        "",
        "lemma sumHiZ_step_add (S : ℤ) (m a b : ℕ) :",
        "    sumHiZ S m (a + b) 0 = sumHiZ S m a 0 + blockHiZ S m a b 0 := by",
        "  rw [sumHiZ_split, blockHiZ_acc, zero_add, sumHiZ_acc]",
        "  ring",
        "",
        f"def v0 : ℤ := {v0}",
        f"def v1 : ℤ := {v1}",
        f"def v2 : ℤ := {v2}",
        f"def h0 : ℤ := {h0}",
        f"def h1 : ℤ := {h1}",
        "",
        "theorem c_v0 : blockLoZ S_val 5 0 10 0 = v0 := by decide",
        "theorem c_v1 : blockLoZ S_val 5 10 10 0 = v1 := by decide",
        "theorem c_v2 : blockLoZ S_val 5 20 10 0 = v2 := by decide",
        "theorem c_h0 : blockHiZ S_val 239 0 10 0 = h0 := by decide",
        "theorem c_h1 : blockHiZ S_val 239 10 10 0 = h1 := by decide",
        "",
        "theorem test_agg_lo : sumLoZ S_val 5 30 0 = v0 + v1 + v2 := by",
        "  rw [show 30 = 20 + 10 from rfl, sumLoZ_step_add]",
        "  rw [show 20 = 10 + 10 from rfl, sumLoZ_step_add]",
        "  rw [show 10 = 0 + 10 from rfl, sumLoZ_step_add]",
        "  simp only [sumLoZ, zero_add]",
        "  rw [c_v0, c_v1, c_v2]",
        "",
        "theorem test_agg_hi : sumHiZ S_val 239 20 0 = h0 + h1 := by",
        "  rw [show 20 = 10 + 10 from rfl, sumHiZ_step_add]",
        "  rw [show 10 = 0 + 10 from rfl, sumHiZ_step_add]",
        "  simp only [sumHiZ, zero_add]",
        "  rw [c_h0, c_h1]",
        "",
        "theorem test_cmp : 16 * (v0 + v1 + v2) - 4 * (h0 + h1) > 0 := by decide",
        "",
        "#print axioms S_val_eq_pow",
        "#print axioms test_agg_lo",
        "#print axioms test_agg_hi",
        "#print axioms test_cmp",
        "",
        "end ZertifikatVortest",
        "",
    ]
    with open("ZertifikatVortest.lean", "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

if __name__ == "__main__":
    generate_vortest()
