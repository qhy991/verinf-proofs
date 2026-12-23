/-! Exact scaled-integer arithmetic for finite binary16 and binary32 words.
The caller checks finiteness before interpreting a decoded value. Both signs
of zero decode to zero. -/
namespace VerInf.Binary

private structure Format where
  fraction : Nat
  exponent : Nat

private def binary16 : Format := ⟨10, 5⟩
private def binary32 : Format := ⟨23, 8⟩

private def Format.field (f : Format) (w : Nat) :=
  w / 2^f.fraction % 2^f.exponent

private def Format.finite (f : Format) (w : Nat) :=
  Nat.blt w (2^(f.fraction + f.exponent + 1)) &&
  Nat.blt (f.field w) (2^f.exponent - 1)

private def Format.decode (f : Format) (w : Nat) : Int :=
  let e := f.field w
  let unit := 2^f.fraction
  let frac := w % unit
  let v := if e = 0 then frac else (unit + frac) * 2^(e - 1)
  if w < 2^(f.fraction + f.exponent) then Int.ofNat v else -(Int.ofNat v)

def finite16 : Nat → Bool := binary16.finite
def finite32 : Nat → Bool := binary32.finite

/-- Units of 2⁻²⁴. -/
def decode16 : Nat → Int := binary16.decode

/-- Units of 2⁻¹⁴⁹. -/
def decode32 : Nat → Int := binary32.decode

/-- Round n / d to the nearest integer with ties to even, for d > 0. -/
def significand (n d : Nat) : Nat :=
  let q := n / d
  let twice := (n % d) * 2
  if twice > d ∨ (twice = d ∧ q % 2 = 1) then q + 1 else q

theorem nearest_even (n d : Nat) (hd : 0 < d) :
    let q := significand n d
    let twice := 2 * (((q * d : Nat) : Int) - (n : Int)).natAbs
    twice ≤ d ∧ (twice = d → q % 2 = 0) := by
  have rem := Nat.mod_lt n hd
  have decomp := Nat.mod_add_div n d
  rw [Nat.mul_comm d] at decomp
  simp only [significand]
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · omega

@[simp] theorem zero_significand (d : Nat) : significand 0 d = 0 := by
  simp [significand]

def roundHalfEvenNat (n s : Nat) := if s = 0 then 0 else significand n s

def roundHalfEven (x : Int) (s : Nat) : Int :=
  let q : Int := roundHalfEvenNat x.natAbs s
  if 0 ≤ x then q else -q

theorem signed_error (x : Int) (d : Nat) (hd : 0 < d) :
    2 * (roundHalfEven x d * (d : Int) - x).natAbs ≤ d := by
  have h := (nearest_even x.natAbs d hd).1
  simp only [roundHalfEven, roundHalfEvenNat, Nat.ne_of_gt hd, ↓reduceIte]
  split <;> simp only [Int.neg_mul, ← Int.natCast_mul] <;> omega

/-! Binary32 spacing and finite addition, in units of 2⁻¹⁴⁹.
The consumer checks that the rounded result is representable. -/

private def chooseShift (n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | bits + 1, lo =>
    let mid := lo + 2^bits
    chooseShift n bits (if n ≥ 2^(23 + mid) then mid else lo)

def spacing (n : Nat) : Nat := 2 ^ chooseShift n 8 0

private theorem search_interval (n bits lo : Nat)
    (low : lo = 0 ∨ 2^(23 + lo) ≤ n) (high : n < 2^(23 + lo + 2^bits)) :
    let k := chooseShift n bits lo
    (k = 0 ∨ 2^(23 + k) ≤ n) ∧ n < 2^(24 + k) := by
  induction bits generalizing lo with
  | zero =>
    simp only [chooseShift, Nat.pow_zero] at *
    rw [show 24 + lo = 23 + lo + 1 by omega]
    exact ⟨low, high⟩
  | succ bits ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc,
        show 23 + lo + 2^bits = 23 + (lo + 2^bits) by omega] at high
    simp only [chooseShift]
    split
    · exact ih _ (.inr (by assumption)) high
    · apply ih _ low
      rw [Nat.add_assoc]
      omega

set_option exponentiation.threshold 300 in
/-- Below 2²⁷⁸ units, locate the binade with a minimum spacing of one unit. -/
theorem spacing_spec (n : Nat) (h : n < 2^278) :
    ∃ k, spacing n = 2^k ∧ (k = 0 ∨ 2^(23 + k) ≤ n) ∧ n < 2^(24 + k) :=
  ⟨chooseShift n 8 0, rfl, search_interval n 8 0 (.inl rfl)
    (Nat.lt_trans h (by decide))⟩

def add32 (a b : Int) : Int :=
  let d := spacing (a + b).natAbs
  roundHalfEven (a + b) d * (d : Int)

theorem add32_error (a b : Int) :
    2 * (add32 a b - (a + b)).natAbs ≤ spacing (a + b).natAbs :=
  signed_error _ _ (Nat.pow_pos (by decide : 0 < 2))

end VerInf.Binary
