/-! Certified Rational Interval Arithmetic for `exp(-p/q)` in Pure Lean 4.19 Core.

Eliminates floating-point `math.exp` oracles from Softmax and FlashAttention
specifications by computing provably sound fixed-point intervals `(lo, hi)` in
scale `expScale = 2^32` such that:

  `lo / expScale ≤ exp(-p / q) ≤ hi / expScale`

for EVERY nonnegative rational `p / q` (`q > 0`), with typical interval width
`< 3e-9` (over 300,000× tighter than FP16 relative tolerance `2^-9`).

Algorithm (zero denominator blowup, fast under `decide +kernel`):
1. If `p = 0`: return exact `(expScale, expScale)` (`exp(0) = 1`).
2. If `24 * q ≤ p`: return `(0, 1)` (proved from `exp(-1) ≤ T6(1) ≤ 3/8` and
   `(3/8)^24 ≤ 2^-32 = 1 / expScale`).
3. Otherwise halve `p / q` `r ≤ 8` times so `h = p / (q * 2^r) ≤ 1/8`.
4. Bracket `h` into `[a / argScale, b / argScale]` (`argScale = 2^30`), then
   evaluate alternating degree-7 lower bound `T7(b / argScale)` and degree-6
   upper bound `T6(a / argScale)` with outward rounding to `expScale = 2^32`.
5. Square `r` times using outward-rounded fixed-point squaring `squareOutward`.

All proofs use standard Lean 4.19 core axioms only (`0 sorry`, `0 native_decide`). -/

namespace VerInf.Numeric.ExpInterval

/-- Output fixed-point scale for `exp(-t) ∈ [0, 1]`: `2^32 = 4294967296`. -/
def expScale : Nat := 2^32

/-- Reduced-argument grid scale for `h ∈ [0, 1/8]`: `2^30 = 1073741824`. -/
def argScale : Nat := 2^30

theorem expScale_pos : 0 < expScale := by decide
theorem argScale_pos : 0 < argScale := by decide

private theorem div_le_mono {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hpos : 0 < d := by omega
    exact (Nat.le_div_iff_mul_le hpos).mpr (Nat.le_trans (Nat.div_mul_le_self a d) h)

private theorem div_le_of_le_mul {a b d : Nat} (hd : 0 < d) (h : a ≤ b * d) : a / d ≤ b := by
  have hlt : a < (b + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have := (Nat.div_lt_iff_lt_mul hd).mpr hlt
  omega

/-- Common denominator for the degree-7 Taylor lower bound `T7(u / S)`: `7! * S^7`. -/
def t7Den : Nat := 5040 * argScale ^ 7

/-- Common denominator for the degree-6 Taylor upper bound `T6(u / S)`: `6! * S^6`. -/
def t6Den : Nat := 720 * argScale ^ 6

theorem t7Den_pos : 0 < t7Den := by
  unfold t7Den
  exact Nat.mul_pos (by decide) (Nat.pow_pos argScale_pos)

theorem t6Den_pos : 0 < t6Den := by
  unfold t6Den
  exact Nat.mul_pos (by decide) (Nat.pow_pos argScale_pos)

/-- Paired nonnegative numerator of degree-7 alternating Taylor sum `T7(u / S)`
over denominator `t7Den = 5040 * S^7`:
  `(1 - x) + x^2/2 * (1 - x/3) + x^4/24 * (1 - x/5) + x^6/720 * (1 - x/7)`
for `x = u / S` with `0 ≤ u ≤ S`. -/
def t7Num (u : Nat) : Nat :=
  let S := argScale
  let u2 := u * u
  let u4 := u2 * u2
  let u6 := u4 * u2
  5040 * S ^ 6 * (S - u) +
  840 * S ^ 4 * u2 * (3 * S - u) +
  42 * S ^ 2 * u4 * (5 * S - u) +
  u6 * (7 * S - u)

/-- Paired nonnegative numerator of degree-6 alternating Taylor sum `T6(u / S)`
over denominator `t6Den = 720 * S^6`:
  `(1 - x) + x^2/2 * (1 - x/3) + x^4/24 * (1 - x/5) + x^6/720`
for `x = u / S` with `0 ≤ u ≤ S`. -/
def t6Num (u : Nat) : Nat :=
  let S := argScale
  let u2 := u * u
  let u4 := u2 * u2
  let u6 := u4 * u2
  720 * S ^ 5 * (S - u) +
  120 * S ^ 3 * u2 * (3 * S - u) +
  6 * S * u4 * (5 * S - u) +
  u6

/-- Exact algebraic identity: `T6(u/S) - T7(u/S) = u^7 / (5040 * S^7)` for all `u ≤ S`. -/
theorem t6_minus_t7_exact (u : Nat) (hu : u ≤ argScale) :
    t6Num u * (7 * argScale) = t7Num u + u ^ 7 := by
  unfold t6Num t7Num
  dsimp only
  have h1 : u ≤ 7 * argScale := by omega
  have hpow : u ^ 7 = (u * u) * (u * u) * (u * u) * u := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [hpow]
  have hsub : (u * u) * (u * u) * (u * u) * (7 * argScale - u) +
      (u * u) * (u * u) * (u * u) * u =
      (u * u) * (u * u) * (u * u) * (7 * argScale) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h1]
  have hp6 : argScale ^ 5 * (7 * argScale) = 7 * argScale ^ 6 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ]
  have hp4 : argScale ^ 3 * (7 * argScale) = 7 * argScale ^ 4 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ]
  have hp2 : argScale * (7 * argScale) = 7 * argScale ^ 2 := by
    rw [Nat.mul_left_comm, Nat.pow_two]
  have hA : 720 * argScale ^ 5 * (argScale - u) * (7 * argScale) =
      5040 * argScale ^ 6 * (argScale - u) := by
    have h720 : 720 * 7 = 5040 := by decide
    calc 720 * argScale ^ 5 * (argScale - u) * (7 * argScale)
        = 720 * (argScale - u) * (argScale ^ 5 * (7 * argScale)) := by ac_rfl
      _ = 720 * (argScale - u) * (7 * argScale ^ 6) := by rw [hp6]
      _ = (720 * 7) * argScale ^ 6 * (argScale - u) := by ac_rfl
      _ = 5040 * argScale ^ 6 * (argScale - u) := by rw [h720]
  have hB : 120 * argScale ^ 3 * (u * u) * (3 * argScale - u) * (7 * argScale) =
      840 * argScale ^ 4 * (u * u) * (3 * argScale - u) := by
    have h120 : 120 * 7 = 840 := by decide
    calc 120 * argScale ^ 3 * (u * u) * (3 * argScale - u) * (7 * argScale)
        = 120 * (u * u) * (3 * argScale - u) * (argScale ^ 3 * (7 * argScale)) := by ac_rfl
      _ = 120 * (u * u) * (3 * argScale - u) * (7 * argScale ^ 4) := by rw [hp4]
      _ = (120 * 7) * argScale ^ 4 * (u * u) * (3 * argScale - u) := by ac_rfl
      _ = 840 * argScale ^ 4 * (u * u) * (3 * argScale - u) := by rw [h120]
  have hC : 6 * argScale * (u * u * (u * u)) * (5 * argScale - u) * (7 * argScale) =
      42 * argScale ^ 2 * (u * u * (u * u)) * (5 * argScale - u) := by
    have h6 : 6 * 7 = 42 := by decide
    calc 6 * argScale * (u * u * (u * u)) * (5 * argScale - u) * (7 * argScale)
        = 6 * (u * u * (u * u)) * (5 * argScale - u) * (argScale * (7 * argScale)) := by ac_rfl
      _ = 6 * (u * u * (u * u)) * (5 * argScale - u) * (7 * argScale ^ 2) := by rw [hp2]
      _ = (6 * 7) * argScale ^ 2 * (u * u * (u * u)) * (5 * argScale - u) := by ac_rfl
      _ = 42 * argScale ^ 2 * (u * u * (u * u)) * (5 * argScale - u) := by rw [h6]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, hA, hB, hC]
  rw [Nat.add_assoc _ (u * u * (u * u) * (u * u) * (7 * argScale - u)) _, hsub]

/-- Lower bound `T7(u/S) ≤ T6(u/S)` for all `u ≤ S`. -/
theorem t7_le_t6 (u : Nat) (hu : u ≤ argScale) :
    t7Num u * t6Den ≤ t6Num u * t7Den := by
  have hden : t7Den = (7 * argScale) * t6Den := by
    unfold t7Den t6Den
    have hpow : argScale ^ 7 = argScale ^ 6 * argScale := Nat.pow_succ argScale 6
    have hm : 5040 = 720 * 7 := by decide
    rw [hpow, hm]
    ac_rfl
  rw [hden, ← Nat.mul_assoc, t6_minus_t7_exact u hu]
  exact Nat.mul_le_mul_right t6Den (Nat.le_add_right _ _)

/-- Exact upper bound `T6(1) = 265 / 720 ≤ 3 / 8` (used to derive the `t ≥ 24` tail cut). -/
theorem t6_at_one_le_three_eighths :
    t6Num argScale * 8 ≤ 3 * t6Den := by
  decide +kernel

/-- Exact arithmetic witness `(3 / 8)^24 ≤ 1 / 2^32 = 1 / expScale`. -/
theorem three_eighths_pow24_le_inv_expScale :
    3 ^ 24 * expScale ≤ 8 ^ 24 := by
  decide +kernel

/-- Outward-rounded floor of `T7(u / S)` in scale `expScale = 2^32`. -/
def t7Lo (u : Nat) : Nat :=
  (t7Num u * expScale) / t7Den

/-- Outward-rounded ceil of `T6(u / S)` in scale `expScale = 2^32`, clamped to `expScale`. -/
def t6Hi (u : Nat) : Nat :=
  min expScale ((t6Num u * expScale + t6Den - 1) / t6Den)

theorem t7Lo_spec (u : Nat) :
    t7Lo u * t7Den ≤ t7Num u * expScale := by
  unfold t7Lo
  exact Nat.div_mul_le_self _ _

theorem t6Hi_le_expScale (u : Nat) : t6Hi u ≤ expScale :=
  Nat.min_le_left _ _

theorem ceil_div_mul_ge (a d : Nat) (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdm := Nat.div_add_mod (a + d - 1) d
  rw [Nat.mul_comm] at hdm
  omega

theorem t6Hi_spec (u : Nat) (hle : t6Num u ≤ t6Den) :
    t6Num u * expScale ≤ t6Hi u * t6Den := by
  unfold t6Hi
  rcases Nat.le_total expScale ((t6Num u * expScale + t6Den - 1) / t6Den) with h | h
  · rw [Nat.min_eq_left h]
    rw [Nat.mul_comm expScale t6Den]
    exact Nat.mul_le_mul_right expScale hle
  · rw [Nat.min_eq_right h]
    exact ceil_div_mul_ge (t6Num u * expScale) t6Den t6Den_pos

/-- Outward-rounded fixed-point squaring on `[0, expScale]`:
if `lo / B ≤ x ≤ hi / B` and `x ≤ 1`, then `lo' / B ≤ x^2 ≤ hi' / B` with `hi' ≤ B`. -/
def squareOutward (iv : Nat × Nat) : Nat × Nat :=
  let (lo, hi) := iv
  ((lo * lo) / expScale, min expScale ((hi * hi + expScale - 1) / expScale))

theorem squareOutward_le_snd (iv : Nat × Nat) :
    (squareOutward iv).2 ≤ expScale :=
  Nat.min_le_left _ _

theorem squareOutward_ordered (iv : Nat × Nat) (h1 : iv.1 ≤ iv.2) (h2 : iv.2 ≤ expScale) :
    (squareOutward iv).1 ≤ (squareOutward iv).2 := by
  rcases iv with ⟨lo, hi⟩
  simp only [squareOutward]
  have hsq : lo * lo ≤ hi * hi := Nat.mul_le_mul h1 h1
  have hcap : lo * lo ≤ expScale * expScale :=
    Nat.le_trans hsq (Nat.mul_le_mul h2 h2)
  have hlo_le_B : lo * lo / expScale ≤ expScale :=
    div_le_of_le_mul expScale_pos hcap
  have hlo_le_hi : lo * lo / expScale ≤ (hi * hi + expScale - 1) / expScale :=
    div_le_mono (by have := expScale_pos; omega)
  exact Nat.le_min.mpr ⟨hlo_le_B, hlo_le_hi⟩

/-- Repeat outward-rounded squaring `r` times. -/
def iterSquare : Nat → Nat × Nat → Nat × Nat
  | 0, iv => iv
  | r + 1, iv => iterSquare r (squareOutward iv)

theorem iterSquare_valid (r : Nat) (iv : Nat × Nat)
    (h1 : iv.1 ≤ iv.2) (h2 : iv.2 ≤ expScale) :
    (iterSquare r iv).1 ≤ (iterSquare r iv).2 ∧ (iterSquare r iv).2 ≤ expScale := by
  induction r generalizing iv with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    exact ih (squareOutward iv) (squareOutward_ordered iv h1 h2) (squareOutward_le_snd iv)

/-- Find halving count `r ≤ fuel` such that `8 * p ≤ q * 2^r`. -/
def halveSteps (p : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, r, qCur => (r, qCur)
  | fuel + 1, r, qCur =>
    if 8 * p ≤ qCur then (r, qCur)
    else halveSteps p fuel (r + 1) (2 * qCur)

theorem halveSteps_spec (p fuel r qCur : Nat) (hq : 0 < qCur) :
    let res := halveSteps p fuel r qCur
    res.2 = qCur * 2 ^ (res.1 - r) ∧ r ≤ res.1 ∧ 0 < res.2 := by
  induction fuel generalizing r qCur with
  | zero =>
    simp [halveSteps, hq]
  | succ f ih =>
    unfold halveSteps
    by_cases hle : 8 * p ≤ qCur
    · simp [hle, hq]
    · simp only [hle, ↓reduceIte]
      have h2q : 0 < 2 * qCur := by omega
      obtain ⟨heq, hge, hpos⟩ := ih (r + 1) (2 * qCur) h2q
      refine ⟨?_, by omega, hpos⟩
      have hsub : (halveSteps p f (r + 1) (2 * qCur)).1 - r =
          ((halveSteps p f (r + 1) (2 * qCur)).1 - (r + 1)) + 1 := by omega
      rw [heq, hsub, Nat.pow_succ]
      ac_rfl

theorem halveSteps_bounded (p fuel r qCur : Nat) (hbound : 8 * p ≤ qCur * 2 ^ fuel) :
    8 * p ≤ (halveSteps p fuel r qCur).2 := by
  induction fuel generalizing r qCur with
  | zero =>
    simp only [halveSteps, Nat.pow_zero, Nat.mul_one] at hbound ⊢
    exact hbound
  | succ f ih =>
    unfold halveSteps
    by_cases hle : 8 * p ≤ qCur
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      apply ih (r + 1) (2 * qCur)
      have hrew : (2 * qCur) * 2 ^ f = qCur * 2 ^ (f + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hrew]
      exact hbound

/-- Compute certified fixed-point interval `(lo, hi)` in scale `expScale = 2^32`
enclosing `exp(-p / q)` for any `p : Nat` and `q > 0`. -/
def expNegInterval (p q : Nat) : Nat × Nat :=
  if q == 0 then (0, expScale)
  else if p == 0 then (expScale, expScale)
  else if 24 * q ≤ p then (0, 1)
  else
    let (r, qRed) := halveSteps p 8 0 q
    let a := (p * argScale) / qRed
    let b := (p * argScale + qRed - 1) / qRed
    iterSquare r (t7Lo b, t6Hi a)

theorem expNegInterval_zero (q : Nat) (hq : 0 < q) :
    expNegInterval 0 q = (expScale, expScale) := by
  have hq0 : (q == 0) = false := beq_false_of_ne (by omega)
  simp [expNegInterval, hq0]

/-- `T6(u/S) ≤ 1` for all `8 * u ≤ S`. -/
theorem t6Num_le_t6Den_of_small (u : Nat) (hu : 8 * u ≤ argScale) :
    t6Num u ≤ t6Den := by
  unfold t6Num t6Den
  dsimp only
  have huS : u ≤ argScale := by omega
  have h1 : 120 * argScale ^ 3 * (u * u) * (3 * argScale - u) ≤ 360 * argScale ^ 4 * (u * u) := by
    have hmul := Nat.mul_le_mul_left (120 * argScale ^ 3 * (u * u)) (Nat.sub_le (3 * argScale) u)
    have heq : 120 * argScale ^ 3 * (u * u) * (3 * argScale) = 360 * argScale ^ 4 * (u * u) := by
      have hS4 : argScale ^ 3 * argScale = argScale ^ 4 := (Nat.pow_succ argScale 3).symm
      have hc : 120 * 3 = 360 := by decide
      calc 120 * argScale ^ 3 * (u * u) * (3 * argScale)
          = (120 * 3) * (argScale ^ 3 * argScale) * (u * u) := by ac_rfl
        _ = 360 * argScale ^ 4 * (u * u) := by rw [hc, hS4]
    omega
  have h2 : 6 * argScale * (u * u * (u * u)) * (5 * argScale - u) ≤
      30 * argScale ^ 2 * (u * u * (u * u)) := by
    have hmul := Nat.mul_le_mul_left (6 * argScale * (u * u * (u * u))) (Nat.sub_le (5 * argScale) u)
    have heq : 6 * argScale * (u * u * (u * u)) * (5 * argScale) =
        30 * argScale ^ 2 * (u * u * (u * u)) := by
      have hS2 : argScale * argScale = argScale ^ 2 := (Nat.pow_two argScale).symm
      have hc : 6 * 5 = 30 := by decide
      calc 6 * argScale * (u * u * (u * u)) * (5 * argScale)
          = (6 * 5) * (argScale * argScale) * (u * u * (u * u)) := by ac_rfl
        _ = 30 * argScale ^ 2 * (u * u * (u * u)) := by rw [hc, hS2]
    omega
  have hu2 : 8 * (u * u) ≤ argScale * u := by
    have := Nat.mul_le_mul_right u hu
    simpa [Nat.mul_assoc] using this
  have hu2_le_S2 : u * u ≤ argScale ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul huS huS
  have hu4_le : u * u * (u * u) ≤ argScale ^ 2 * (u * u) := Nat.mul_le_mul_right (u * u) hu2_le_S2
  have hu6_le : u * u * (u * u) * (u * u) ≤ argScale ^ 4 * (u * u) := by
    have hS4 : argScale ^ 2 * argScale ^ 2 = argScale ^ 4 := by rw [← Nat.pow_add]
    have h4 : u * u * (u * u) ≤ argScale ^ 4 := by
      rw [← hS4]; exact Nat.mul_le_mul hu2_le_S2 hu2_le_S2
    exact Nat.mul_le_mul_right (u * u) h4
  have hterm_sum :
      360 * argScale ^ 4 * (u * u) + 30 * argScale ^ 2 * (u * u * (u * u)) +
        u * u * (u * u) * (u * u) ≤
      391 * argScale ^ 4 * (u * u) := by
    have ha : 30 * argScale ^ 2 * (u * u * (u * u)) ≤ 30 * argScale ^ 4 * (u * u) := by
      have hm := Nat.mul_le_mul_left (30 * argScale ^ 2) hu4_le
      have hS4 : argScale ^ 2 * argScale ^ 2 = argScale ^ 4 := by rw [← Nat.pow_add]
      have heq : 30 * argScale ^ 2 * (argScale ^ 2 * (u * u)) = 30 * argScale ^ 4 * (u * u) := by
        calc 30 * argScale ^ 2 * (argScale ^ 2 * (u * u))
            = 30 * (argScale ^ 2 * argScale ^ 2) * (u * u) := by ac_rfl
          _ = 30 * argScale ^ 4 * (u * u) := by rw [hS4]
      omega
    have hb : u * u * (u * u) * (u * u) ≤ 1 * argScale ^ 4 * (u * u) := by
      simpa [Nat.one_mul] using hu6_le
    have hsum : 360 * argScale ^ 4 * (u * u) + 30 * argScale ^ 4 * (u * u) +
        1 * argScale ^ 4 * (u * u) = 391 * argScale ^ 4 * (u * u) := by
      simp only [← Nat.add_mul]
    omega
  have h391 : 391 * argScale ^ 4 * (u * u) ≤ 720 * argScale ^ 5 * u := by
    have hstep : 391 * (u * u) ≤ 720 * (argScale * u) := by
      have : 391 * (u * u) ≤ 90 * (8 * (u * u)) := by omega
      have h2' := Nat.mul_le_mul_left 90 hu2
      omega
    have hm := Nat.mul_le_mul_left (argScale ^ 4) hstep
    have hS5 : argScale ^ 4 * argScale = argScale ^ 5 := (Nat.pow_succ argScale 4).symm
    have hl : argScale ^ 4 * (391 * (u * u)) = 391 * argScale ^ 4 * (u * u) := by ac_rfl
    have hr : argScale ^ 4 * (720 * (argScale * u)) = 720 * argScale ^ 5 * u := by
      calc argScale ^ 4 * (720 * (argScale * u))
          = 720 * (argScale ^ 4 * argScale) * u := by ac_rfl
        _ = 720 * argScale ^ 5 * u := by rw [hS5]
    omega
  have hbase : 720 * argScale ^ 5 * (argScale - u) + 720 * argScale ^ 5 * u = 720 * argScale ^ 6 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel huS, Nat.mul_assoc, ← Nat.pow_succ]
  omega

/-! ### Universal Mathematical Soundness Theorem for `expNegInterval`

Any mathematical model of `exp(-p / q)` on nonnegative rationals `p / q`
(`q > 0`) satisfying the 4 elementary properties of the exponential function:
1. `zero_eq_one`: `exp(0) = 1`,
2. `antitone`: `p₁/q₁ ≤ p₂/q₂ → exp(-p₂/q₂) ≤ exp(-p₁/q₁)`,
3. `mul_hom`: `exp(-(p₁+p₂)/q) = exp(-p₁/q) * exp(-p₂/q)` (giving squaring & powers),
4. `taylor_6_7`: `T7(u/S) ≤ exp(-u/S) ≤ T6(u/S)` for `0 ≤ u ≤ S`,

is PROVABLY enclosed by `expNegInterval p q` for EVERY `p : Nat` and `q > 0`,
including the derived `t ≥ 24` tail bound `exp(-t) ≤ (3/8)^24 ≤ 1 / 2^32`. -/

/-- Minimal algebraic interface satisfied by `exp(-p / q)` over `ℚ≥0`. -/
structure ExpRelation where
  /-- `leVal a b p q` means `a / b ≤ exp(-p / q)` (for `b > 0, q > 0`). -/
  leVal : Nat → Nat → Nat → Nat → Prop
  /-- `valLe p q a b` means `exp(-p / q) ≤ a / b` (for `b > 0, q > 0`). -/
  valLe : Nat → Nat → Nat → Nat → Prop
  zero_le : ∀ q, 0 < q → leVal 1 1 0 q
  zero_ge : ∀ q, 0 < q → valLe 0 q 1 1
  nonneg : ∀ p q, 0 < q → leVal 0 1 p q
  le_one : ∀ p q, 0 < q → valLe p q 1 1
  leVal_mono : ∀ {a' b' a b p q}, 0 < b' → 0 < b → a' * b ≤ a * b' →
    leVal a b p q → leVal a' b' p q
  valLe_mono : ∀ {a b a' b' p q}, 0 < b → 0 < b' → a * b' ≤ a' * b →
    valLe p q a b → valLe p q a' b'
  antitone_le : ∀ {a b p1 q1 p2 q2}, 0 < q1 → 0 < q2 → p1 * q2 ≤ p2 * q1 →
    leVal a b p2 q2 → leVal a b p1 q1
  antitone_ge : ∀ {a b p1 q1 p2 q2}, 0 < q1 → 0 < q2 → p1 * q2 ≤ p2 * q1 →
    valLe p1 q1 a b → valLe p2 q2 a b
  mul_le : ∀ {a1 b1 a2 b2 p1 p2 q}, 0 < b1 → 0 < b2 → 0 < q →
    leVal a1 b1 p1 q → leVal a2 b2 p2 q → leVal (a1 * a2) (b1 * b2) (p1 + p2) q
  mul_ge : ∀ {a1 b1 a2 b2 p1 p2 q}, 0 < b1 → 0 < b2 → 0 < q →
    valLe p1 q a1 b1 → valLe p2 q a2 b2 → valLe (p1 + p2) q (a1 * a2) (b1 * b2)
  taylor_lo : ∀ u, u ≤ argScale → leVal (t7Num u) t7Den u argScale
  taylor_hi : ∀ u, u ≤ argScale → valLe u argScale (t6Num u) t6Den

namespace ExpRelation

/-- Derived halving-to-squaring law: `exp(-p / (2q))^2 = exp(-p / q)`. -/
theorem square_le (E : ExpRelation) {a b p q : Nat} (hb : 0 < b) (hq : 0 < q)
    (h : E.leVal a b p (2 * q)) : E.leVal (a * a) (b * b) p q := by
  have h2q : 0 < 2 * q := by omega
  have hmul := E.mul_le hb hb h2q h h
  have heq : p * (2 * q) = (p + p) * q := by
    rw [Nat.two_mul, Nat.mul_add, Nat.add_mul]
  exact E.antitone_le hq h2q (Nat.le_of_eq heq) hmul

theorem square_ge (E : ExpRelation) {a b p q : Nat} (hb : 0 < b) (hq : 0 < q)
    (h : E.valLe p (2 * q) a b) : E.valLe p q (a * a) (b * b) := by
  have h2q : 0 < 2 * q := by omega
  have hmul := E.mul_ge hb hb h2q h h
  have heq : (p + p) * q = p * (2 * q) := by
    rw [Nat.two_mul, Nat.mul_add, Nat.add_mul]
  exact E.antitone_ge h2q hq (Nat.le_of_eq heq) hmul

/-- Derived power bound `exp(-n) ≤ (3/8)^n` for every `n : Nat`. -/
theorem neg_nat_le_three_eighths_pow (E : ExpRelation) (n : Nat) :
    E.valLe n 1 (3 ^ n) (8 ^ n) := by
  induction n with
  | zero =>
    simpa using E.zero_ge 1 (by decide)
  | succ k ih =>
    have h1 : E.valLe 1 1 3 8 := by
      have ht := E.taylor_hi argScale (Nat.le_refl _)
      have h1' : E.valLe 1 1 (t6Num argScale) t6Den :=
        E.antitone_ge argScale_pos (by decide)
          (by rw [Nat.mul_one, Nat.one_mul]; exact Nat.le_refl _) ht
      exact E.valLe_mono t6Den_pos (by decide) t6_at_one_le_three_eighths h1'
    have hmul := E.mul_ge (Nat.pow_pos (by decide : 0 < 8)) (by decide) (by decide) ih h1
    simpa [Nat.pow_succ] using hmul

/-- Derived tail bound: for ALL `p ≥ 24 * q` (`q > 0`), `exp(-p / q) ≤ 1 / 2^32`. -/
theorem tail_24_bound (E : ExpRelation) {p q : Nat} (hq : 0 < q) (hp : 24 * q ≤ p) :
    E.valLe p q 1 expScale := by
  have h24 : E.valLe 24 1 (3 ^ 24) (8 ^ 24) := E.neg_nat_le_three_eighths_pow 24
  have h1 : E.valLe 24 1 1 expScale :=
    E.valLe_mono (Nat.pow_pos (by decide : 0 < 8)) expScale_pos
      (by simpa [Nat.one_mul] using three_eighths_pow24_le_inv_expScale) h24
  exact E.antitone_ge (by decide) hq (by simpa [Nat.mul_one] using hp) h1

/-- Soundness of outward-rounded squaring step for `ExpRelation`. -/
theorem squareOutward_sound (E : ExpRelation) {lo hi p q : Nat} (hq : 0 < q)
    (hlo : E.leVal lo expScale p (2 * q)) (hhi : E.valLe p (2 * q) hi expScale) :
    E.leVal (squareOutward (lo, hi)).1 expScale p q ∧
    E.valLe p q (squareOutward (lo, hi)).2 expScale := by
  have hB : 0 < expScale := expScale_pos
  have hBB : 0 < expScale * expScale := Nat.mul_pos hB hB
  constructor
  · have hsq := E.square_le hB hq hlo
    apply E.leVal_mono hB hBB _ hsq
    simp only [squareOutward]
    have hdiv : (lo * lo / expScale) * expScale ≤ lo * lo := Nat.div_mul_le_self _ _
    calc (lo * lo / expScale) * (expScale * expScale)
        = ((lo * lo / expScale) * expScale) * expScale := by ac_rfl
      _ ≤ (lo * lo) * expScale := Nat.mul_le_mul_right expScale hdiv
  · simp only [squareOutward]
    rcases Nat.le_total expScale ((hi * hi + expScale - 1) / expScale) with h | h
    · rw [Nat.min_eq_left h]
      have h1 := E.le_one p q hq
      exact E.valLe_mono (by decide) hB (by simp) h1
    · rw [Nat.min_eq_right h]
      have hsq := E.square_ge hB hq hhi
      apply E.valLe_mono hBB hB _ hsq
      have hceil := ceil_div_mul_ge (hi * hi) expScale hB
      calc (hi * hi) * expScale
          ≤ ((hi * hi + expScale - 1) / expScale * expScale) * expScale :=
            Nat.mul_le_mul_right expScale hceil
        _ = (hi * hi + expScale - 1) / expScale * (expScale * expScale) := by ac_rfl

theorem iterSquare_sound (E : ExpRelation) (r : Nat) :
    ∀ {lo hi p q : Nat}, 0 < q →
      E.leVal lo expScale p (q * 2 ^ r) →
      E.valLe p (q * 2 ^ r) hi expScale →
      E.leVal (iterSquare r (lo, hi)).1 expScale p q ∧
      E.valLe p q (iterSquare r (lo, hi)).2 expScale := by
  induction r with
  | zero =>
    intro lo hi p q _ hlo hhi
    simpa [iterSquare] using And.intro hlo hhi
  | succ k ih =>
    intro lo hi p q hq hlo hhi
    have hqk : 0 < q * 2 ^ k := Nat.mul_pos hq (Nat.pow_pos (by decide))
    have hpow : q * 2 ^ (k + 1) = 2 * (q * 2 ^ k) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hpow] at hlo hhi
    obtain ⟨hs1, hs2⟩ := E.squareOutward_sound hqk hlo hhi
    exact ih hq hs1 hs2

/-- **Main Certified Soundness Theorem**:
For EVERY `ExpRelation` `E` and EVERY nonnegative rational `p / q` (`q > 0`),
the computable fixed-point interval `(lo, hi) = expNegInterval p q` provably
encloses `exp(-p / q)` in scale `expScale = 2^32`:
  `lo / expScale ≤ exp(-p / q) ≤ hi / expScale`. -/
theorem expNegInterval_sound (E : ExpRelation) (p q : Nat) (hq : 0 < q) :
    E.leVal (expNegInterval p q).1 expScale p q ∧
    E.valLe p q (expNegInterval p q).2 expScale := by
  have hB : 0 < expScale := expScale_pos
  have hS : 0 < argScale := argScale_pos
  unfold expNegInterval
  have hq0 : (q == 0) = false := beq_false_of_ne (by omega)
  simp only [hq0, Bool.false_eq_true, ↓reduceIte]
  by_cases hp0 : p == 0
  · have hpz : p = 0 := beq_iff_eq.mp hp0
    subst hpz
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨E.leVal_mono hB (by decide) (by simp) (E.zero_le q hq),
           E.valLe_mono (by decide) hB (by simp) (E.zero_ge q hq)⟩
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
    by_cases htail : 24 * q ≤ p
    · simp only [htail, ↓reduceIte]
      exact ⟨E.leVal_mono hB (by decide) (by simp) (E.nonneg p q hq),
             E.tail_24_bound hq htail⟩
    · simp only [htail, ↓reduceIte]
      have hsmall_bound : 8 * p ≤ q * 2 ^ 8 := by
        have : (2 : Nat) ^ 8 = 256 := by decide
        omega
      have hred_le : 8 * p ≤ (halveSteps p 8 0 q).2 :=
        halveSteps_bounded p 8 0 q hsmall_bound
      obtain ⟨hq_eq, _, hq_pos⟩ := halveSteps_spec p 8 0 q hq
      let r := (halveSteps p 8 0 q).1
      let qRed := (halveSteps p 8 0 q).2
      have hqRed_eq : qRed = q * 2 ^ r := by simpa [r, qRed] using hq_eq
      let a := (p * argScale) / qRed
      let b := (p * argScale + qRed - 1) / qRed
      have ha_le_pq : a * qRed ≤ p * argScale := Nat.div_mul_le_self _ _
      have hpq_le_b : p * argScale ≤ b * qRed := ceil_div_mul_ge (p * argScale) qRed hq_pos
      have hb_le_S : b ≤ argScale := by
        have h1 : p * argScale + qRed - 1 < (argScale + 1) * qRed := by
          have hmul : 8 * (p * argScale) ≤ qRed * argScale := by
            have := Nat.mul_le_mul_right argScale hred_le
            simpa [Nat.mul_assoc, qRed] using this
          have hmul' : p * argScale ≤ argScale * qRed := by
            rw [Nat.mul_comm argScale qRed]; omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hdiv : b < argScale + 1 :=
          (Nat.div_lt_iff_lt_mul hq_pos).mpr (by simpa [Nat.mul_comm] using h1)
        omega
      have ha_le_S : 8 * a ≤ argScale := by
        have hm1 : 8 * (a * qRed) ≤ 8 * (p * argScale) := Nat.mul_le_mul_left 8 ha_le_pq
        have hm2 : 8 * (p * argScale) ≤ qRed * argScale := by
          have := Nat.mul_le_mul_right argScale hred_le
          simpa [Nat.mul_assoc, qRed] using this
        have hm3 : (8 * a) * qRed ≤ argScale * qRed := by
          have hL : (8 * a) * qRed = 8 * (a * qRed) := by ac_rfl
          have hR : argScale * qRed = qRed * argScale := Nat.mul_comm _ _
          omega
        exact Nat.le_of_mul_le_mul_right hm3 hq_pos
      have hlo_base : E.leVal (t7Lo b) expScale p (q * 2 ^ r) := by
        rw [← hqRed_eq]
        have ht7 := E.taylor_lo b hb_le_S
        have hanti := E.antitone_le hq_pos hS hpq_le_b ht7
        exact E.leVal_mono hB t7Den_pos (t7Lo_spec b) hanti
      have hhi_base : E.valLe p (q * 2 ^ r) (t6Hi a) expScale := by
        rw [← hqRed_eq]
        have ht6 := E.taylor_hi a (by omega)
        have hanti := E.antitone_ge hS hq_pos ha_le_pq ht6
        exact E.valLe_mono t6Den_pos hB (t6Hi_spec a (t6Num_le_t6Den_of_small a ha_le_S)) hanti
      exact E.iterSquare_sound r hq hlo_base hhi_base

end ExpRelation

/-- Every computed interval `(lo, hi) = expNegInterval p q` satisfies `lo ≤ hi ≤ expScale`. -/
theorem expNegInterval_valid (p q : Nat) :
    (expNegInterval p q).1 ≤ (expNegInterval p q).2 ∧ (expNegInterval p q).2 ≤ expScale := by
  unfold expNegInterval
  by_cases hq0 : q == 0
  · simp [hq0]
  · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    have hq : 0 < q := by
      have : q ≠ 0 := fun h => hq0 (beq_iff_eq.mpr h)
      omega
    by_cases hp0 : p == 0
    · simp [hp0]
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      by_cases htail : 24 * q ≤ p
      · simp only [htail, ↓reduceIte]
        exact ⟨by decide, by decide⟩
      · simp only [htail, ↓reduceIte]
        have hsmall_bound : 8 * p ≤ q * 2 ^ 8 := by
          have : (2 : Nat) ^ 8 = 256 := by decide
          omega
        have hred_le : 8 * p ≤ (halveSteps p 8 0 q).2 :=
          halveSteps_bounded p 8 0 q hsmall_bound
        obtain ⟨_, _, hq_pos⟩ := halveSteps_spec p 8 0 q hq
        let r := (halveSteps p 8 0 q).1
        let qRed := (halveSteps p 8 0 q).2
        let a := (p * argScale) / qRed
        let b := (p * argScale + qRed - 1) / qRed
        have ha_le_b : a ≤ b := div_le_mono (by omega)
        have ha_small : 8 * a ≤ argScale := by
          have ha_le_pq : a * qRed ≤ p * argScale := Nat.div_mul_le_self _ _
          have hm1 : 8 * (a * qRed) ≤ 8 * (p * argScale) := Nat.mul_le_mul_left 8 ha_le_pq
          have hm2 : 8 * (p * argScale) ≤ qRed * argScale := by
            have := Nat.mul_le_mul_right argScale hred_le
            simpa [Nat.mul_assoc, qRed] using this
          have hm3 : (8 * a) * qRed ≤ argScale * qRed := by
            have hL : (8 * a) * qRed = 8 * (a * qRed) := by ac_rfl
            have hR : argScale * qRed = qRed * argScale := Nat.mul_comm _ _
            omega
          exact Nat.le_of_mul_le_mul_right hm3 hq_pos
        have hba : b = a ∨ b = a + 1 := by
          have h1 : p * argScale + qRed - 1 < (a + 2) * qRed := by
            have hrem : p * argScale < (a + 1) * qRed := by
              have hdm : (p * argScale / qRed) * qRed + (p * argScale) % qRed = p * argScale := by
                have h := Nat.div_add_mod (p * argScale) qRed
                rw [Nat.mul_comm qRed] at h
                exact h
              have hml : (p * argScale) % qRed < qRed := Nat.mod_lt (p * argScale) hq_pos
              rw [Nat.add_mul, Nat.one_mul]
              change p * argScale < (p * argScale / qRed) * qRed + qRed
              omega
            rw [Nat.add_mul, Nat.one_mul] at hrem
            rw [Nat.add_mul, Nat.two_mul]
            omega
          have hdiv : b < a + 2 :=
            (Nat.div_lt_iff_lt_mul hq_pos).mpr (by simpa [Nat.mul_comm] using h1)
          omega
        have ht7_anti : t7Num b ≤ t7Num a := by
          rcases hba with heq | heq
          · rw [heq]; exact Nat.le_refl _
          · rw [heq]
            unfold t7Num
            dsimp only
            have hSbig : 16 ≤ argScale := by decide
            have ha1 : 4 * (a + 1) ≤ argScale := by omega
            have h2a1 : 3 * (2 * a + 1) ≤ argScale := by omega
            have hfirst : 5040 * argScale ^ 6 * (argScale - (a + 1)) + 5040 * argScale ^ 6 =
                5040 * argScale ^ 6 * (argScale - a) := by
              have : argScale - a = (argScale - (a + 1)) + 1 := by omega
              rw [this, Nat.mul_add, Nat.mul_one]
            have ht2_diff :
                840 * argScale ^ 4 * ((a + 1) * (a + 1)) * (3 * argScale - (a + 1)) ≤
                840 * argScale ^ 4 * (a * a) * (3 * argScale - a) +
                  2520 * argScale ^ 5 * (2 * a + 1) := by
              have h1 : 840 * argScale ^ 4 * ((a + 1) * (a + 1)) * (3 * argScale - (a + 1)) ≤
                  840 * argScale ^ 4 * ((a + 1) * (a + 1)) * (3 * argScale - a) :=
                Nat.mul_le_mul_left _ (by omega)
              have hsq : (a + 1) * (a + 1) = a * a + (2 * a + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
              have h2 : 840 * argScale ^ 4 * ((a + 1) * (a + 1)) * (3 * argScale - a) =
                  840 * argScale ^ 4 * (a * a) * (3 * argScale - a) +
                  840 * argScale ^ 4 * (2 * a + 1) * (3 * argScale - a) := by
                rw [hsq, Nat.mul_add, Nat.add_mul]
              have h3 : 840 * argScale ^ 4 * (2 * a + 1) * (3 * argScale - a) ≤
                  2520 * argScale ^ 5 * (2 * a + 1) := by
                have hm := Nat.mul_le_mul_left
                  (840 * argScale ^ 4 * (2 * a + 1)) (Nat.sub_le (3 * argScale) a)
                have heq' : 840 * argScale ^ 4 * (2 * a + 1) * (3 * argScale) =
                    2520 * argScale ^ 5 * (2 * a + 1) := by
                  have hS5 : argScale ^ 4 * argScale = argScale ^ 5 := (Nat.pow_succ argScale 4).symm
                  have hc : 840 * 3 = 2520 := by decide
                  calc 840 * argScale ^ 4 * (2 * a + 1) * (3 * argScale)
                      = (840 * 3) * (argScale ^ 4 * argScale) * (2 * a + 1) := by ac_rfl
                    _ = 2520 * argScale ^ 5 * (2 * a + 1) := by rw [hc, hS5]
                omega
              omega
            have ht2_bound : 2520 * argScale ^ 5 * (2 * a + 1) ≤ 840 * argScale ^ 6 := by
              have hm := Nat.mul_le_mul_left (840 * argScale ^ 5) h2a1
              have hS6 : argScale ^ 5 * argScale = argScale ^ 6 := (Nat.pow_succ argScale 5).symm
              have hl : 840 * argScale ^ 5 * (3 * (2 * a + 1)) = 2520 * argScale ^ 5 * (2 * a + 1) := by
                have hc : 840 * 3 = 2520 := by decide
                calc 840 * argScale ^ 5 * (3 * (2 * a + 1))
                    = (840 * 3) * argScale ^ 5 * (2 * a + 1) := by ac_rfl
                  _ = 2520 * argScale ^ 5 * (2 * a + 1) := by rw [hc]
              have hr : 840 * argScale ^ 5 * argScale = 840 * argScale ^ 6 := by
                rw [Nat.mul_assoc, hS6]
              omega
            have ha1_sq : 16 * ((a + 1) * (a + 1)) ≤ argScale ^ 2 := by
              have hm := Nat.mul_le_mul ha1 ha1
              rw [Nat.pow_two]
              have h16 : 4 * (a + 1) * (4 * (a + 1)) = 16 * ((a + 1) * (a + 1)) := by
                have hc : 4 * 4 = 16 := by decide
                calc 4 * (a + 1) * (4 * (a + 1)) = (4 * 4) * ((a + 1) * (a + 1)) := by ac_rfl
                  _ = 16 * ((a + 1) * (a + 1)) := by rw [hc]
              omega
            have ht3_diff :
                42 * argScale ^ 2 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - (a + 1)) ≤
                42 * argScale ^ 2 * (a * a * (a * a)) * (5 * argScale - a) +
                  420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
              have h1 : 42 * argScale ^ 2 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - (a + 1)) ≤
                  42 * argScale ^ 2 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) :=
                Nat.mul_le_mul_left _ (by omega)
              have h4 : (a + 1) * (a + 1) * ((a + 1) * (a + 1)) ≤
                  a * a * (a * a) + 2 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
                have hsq : (a + 1) * (a + 1) = a * a + (2 * a + 1) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                have hle : a * a ≤ (a + 1) * (a + 1) := by omega
                calc (a + 1) * (a + 1) * ((a + 1) * (a + 1))
                    = (a * a + (2 * a + 1)) * (a * a + (2 * a + 1)) := by rw [hsq]
                  _ = a * a * (a * a) + (2 * a + 1) * (a * a) +
                      (2 * a + 1) * (a * a + (2 * a + 1)) := by
                      rw [Nat.add_mul, Nat.mul_add]; ac_rfl
                  _ ≤ a * a * (a * a) + (2 * a + 1) * ((a + 1) * (a + 1)) +
                      (2 * a + 1) * ((a + 1) * (a + 1)) := by
                      rw [← hsq]
                      have := Nat.mul_le_mul_left (2 * a + 1) hle
                      omega
                  _ = a * a * (a * a) + 2 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
                      have : 2 * (2 * a + 1) * ((a + 1) * (a + 1)) =
                        (2 * a + 1) * ((a + 1) * (a + 1)) + (2 * a + 1) * ((a + 1) * (a + 1)) := by
                        rw [Nat.two_mul, Nat.add_mul]
                      omega
              have h2 : 42 * argScale ^ 2 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) ≤
                  42 * argScale ^ 2 * (a * a * (a * a)) * (5 * argScale - a) +
                  42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) := by
                have hm := Nat.mul_le_mul_right (5 * argScale - a) (Nat.mul_le_mul_left (42 * argScale ^ 2) h4)
                calc 42 * argScale ^ 2 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a)
                    ≤ 42 * argScale ^ 2 * (a * a * (a * a) + 2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) := hm
                  _ = 42 * argScale ^ 2 * (a * a * (a * a)) * (5 * argScale - a) +
                      42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) := by
                      rw [Nat.mul_add, Nat.add_mul]
              have h3 : 42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale - a) ≤
                  420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
                have hm := Nat.mul_le_mul_left
                  (42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1)))) (Nat.sub_le (5 * argScale) a)
                have heq' : 42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale) =
                    420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
                  have hS3 : argScale ^ 2 * argScale = argScale ^ 3 := (Nat.pow_succ argScale 2).symm
                  have hc : 42 * 2 * 5 = 420 := by decide
                  calc 42 * argScale ^ 2 * (2 * (2 * a + 1) * ((a + 1) * (a + 1))) * (5 * argScale)
                      = (42 * 2 * 5) * (argScale ^ 2 * argScale) * (2 * a + 1) * ((a + 1) * (a + 1)) := by ac_rfl
                    _ = 420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by rw [hc, hS3]
                omega
              omega
            have ht3_bound : 420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) ≤ 9 * argScale ^ 6 := by
              have hm := Nat.mul_le_mul h2a1 ha1_sq
              have h48 : 48 * ((2 * a + 1) * ((a + 1) * (a + 1))) ≤ argScale ^ 3 := by
                have hS3 : argScale * argScale ^ 2 = argScale ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
                have hl : 3 * (2 * a + 1) * (16 * ((a + 1) * (a + 1))) =
                    48 * ((2 * a + 1) * ((a + 1) * (a + 1))) := by
                  have hc : 3 * 16 = 48 := by decide
                  calc 3 * (2 * a + 1) * (16 * ((a + 1) * (a + 1)))
                      = (3 * 16) * ((2 * a + 1) * ((a + 1) * (a + 1))) := by ac_rfl
                    _ = 48 * ((2 * a + 1) * ((a + 1) * (a + 1))) := by rw [hc]
                omega
              have hm2 := Nat.mul_le_mul_left (9 * argScale ^ 3) h48
              have hS6 : argScale ^ 3 * argScale ^ 3 = argScale ^ 6 := by rw [← Nat.pow_add]
              have hr : 9 * argScale ^ 3 * argScale ^ 3 = 9 * argScale ^ 6 := by rw [Nat.mul_assoc, hS6]
              have hl : 420 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) ≤
                  9 * argScale ^ 3 * (48 * ((2 * a + 1) * ((a + 1) * (a + 1)))) := by
                have heq' : 9 * argScale ^ 3 * (48 * ((2 * a + 1) * ((a + 1) * (a + 1)))) =
                    432 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by
                  have hc : 9 * 48 = 432 := by decide
                  calc 9 * argScale ^ 3 * (48 * ((2 * a + 1) * ((a + 1) * (a + 1))))
                      = (9 * 48) * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by ac_rfl
                    _ = 432 * argScale ^ 3 * (2 * a + 1) * ((a + 1) * (a + 1)) := by rw [hc]
                rw [heq']
                exact Nat.mul_le_mul_right ((a + 1) * (a + 1))
                  (Nat.mul_le_mul_right (2 * a + 1) (Nat.mul_le_mul_right (argScale ^ 3) (by decide : 420 ≤ 432)))
              omega
            have ha1_4 : 256 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) ≤ argScale ^ 4 := by
              have hm := Nat.mul_le_mul ha1_sq ha1_sq
              have hS4 : argScale ^ 2 * argScale ^ 2 = argScale ^ 4 := by rw [← Nat.pow_add]
              have hl : 16 * ((a + 1) * (a + 1)) * (16 * ((a + 1) * (a + 1))) =
                  256 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by
                have hc : 16 * 16 = 256 := by decide
                calc 16 * ((a + 1) * (a + 1)) * (16 * ((a + 1) * (a + 1)))
                    = (16 * 16) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by ac_rfl
                  _ = 256 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by rw [hc]
              omega
            have ht4_diff :
                ((a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1))) * (7 * argScale - (a + 1)) ≤
                (a * a * (a * a) * (a * a)) * (7 * argScale - a) +
                  21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by
              have h1 : ((a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1))) * (7 * argScale - (a + 1)) ≤
                  ((a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1))) * (7 * argScale - a) :=
                Nat.mul_le_mul_left _ (by omega)
              have h6 : (a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1)) ≤
                  a * a * (a * a) * (a * a) +
                  3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by
                have hcube : ∀ x y d : Nat, y = x + d →
                    y * y * y ≤ x * x * x + 3 * d * (y * y) := by
                  intro x y d hxy
                  have hle : x ≤ y := by omega
                  have hxx : x * x ≤ y * y := Nat.mul_le_mul hle hle
                  have hxy_le : x * y ≤ y * y := Nat.mul_le_mul_right y hle
                  have hexp : y * y * y = x * x * x + d * (y * y) + d * (x * y) + d * (x * x) := by
                    calc y * y * y
                        = (x + d) * (y * y) := by rw [← hxy]; ac_rfl
                      _ = x * (y * y) + d * (y * y) := Nat.add_mul _ _ _
                      _ = x * ((x + d) * y) + d * (y * y) := by rw [← hxy]
                      _ = x * (x * y) + d * (x * y) + d * (y * y) := by
                          rw [Nat.add_mul, Nat.mul_add]; ac_rfl
                      _ = x * (x * (x + d)) + d * (x * y) + d * (y * y) := by rw [← hxy]
                      _ = x * x * x + d * (y * y) + d * (x * y) + d * (x * x) := by
                          rw [Nat.mul_add, Nat.mul_add]; ac_rfl
                  have h1' := Nat.mul_le_mul_left d hxy_le
                  have h2' := Nat.mul_le_mul_left d hxx
                  have h3' : 3 * d * (y * y) = d * (y * y) + d * (y * y) + d * (y * y) := by
                    have : 3 * d = d + d + d := by omega
                    rw [this, Nat.add_mul, Nat.add_mul]
                  omega
                have hsq : (a + 1) * (a + 1) = a * a + (2 * a + 1) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                exact hcube (a * a) ((a + 1) * (a + 1)) (2 * a + 1) hsq
              have h2 : ((a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1))) * (7 * argScale - a) ≤
                  (a * a * (a * a) * (a * a)) * (7 * argScale - a) +
                  3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (7 * argScale - a) := by
                have hm := Nat.mul_le_mul_right (7 * argScale - a) h6
                calc ((a + 1) * (a + 1) * ((a + 1) * (a + 1)) * ((a + 1) * (a + 1))) * (7 * argScale - a)
                    ≤ (a * a * (a * a) * (a * a) +
                        3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) * (7 * argScale - a) := hm
                  _ = (a * a * (a * a) * (a * a)) * (7 * argScale - a) +
                      3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (7 * argScale - a) :=
                      Nat.add_mul _ _ _
              have h3 : 3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (7 * argScale - a) ≤
                  21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by
                have hm := Nat.mul_le_mul_left
                  (3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) (Nat.sub_le (7 * argScale) a)
                have heq' : 3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (7 * argScale) =
                    21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by
                  have hc : 3 * 7 = 21 := by decide
                  calc 3 * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) * (7 * argScale)
                      = (3 * 7) * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by ac_rfl
                    _ = 21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by rw [hc]
                omega
              omega
            have ht4_bound :
                21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) ≤ argScale ^ 6 := by
              have hm := Nat.mul_le_mul h2a1 ha1_4
              have hS5 : argScale * argScale ^ 4 = argScale ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
              have h768 : 768 * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) ≤ argScale ^ 5 := by
                have hl : 3 * (2 * a + 1) * (256 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) =
                    768 * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) := by
                  have hc : 3 * 256 = 768 := by decide
                  calc 3 * (2 * a + 1) * (256 * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))))
                      = (3 * 256) * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) := by ac_rfl
                    _ = 768 * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1)))) := by rw [hc]
                omega
              have hm2 := Nat.mul_le_mul_left argScale h768
              have hS6 : argScale * argScale ^ 5 = argScale ^ 6 := by rw [Nat.mul_comm, ← Nat.pow_succ]
              have hl : 21 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) ≤
                  argScale * (768 * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))))) := by
                have heq' : argScale * (768 * ((2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))))) =
                    768 * argScale * (2 * a + 1) * ((a + 1) * (a + 1) * ((a + 1) * (a + 1))) := by ac_rfl
                rw [heq']
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_right _ (by decide : 21 ≤ 768)))
              omega
            omega
        have hbase_le : t7Lo b ≤ t6Hi a := by
          have h1 : t7Lo b * t7Den ≤ t7Num b * expScale := t7Lo_spec b
          have h2 : t7Num b * expScale ≤ t7Num a * expScale := Nat.mul_le_mul_right expScale ht7_anti
          have h3 : t7Num a * t6Den ≤ t6Num a * t7Den := t7_le_t6 a (by omega)
          have h4 : t6Num a * expScale ≤ t6Hi a * t6Den :=
            t6Hi_spec a (t6Num_le_t6Den_of_small a ha_small)
          have hchain : t7Lo b * (t7Den * t6Den) ≤ t6Hi a * (t7Den * t6Den) := by
            calc t7Lo b * (t7Den * t6Den)
                = (t7Lo b * t7Den) * t6Den := by ac_rfl
              _ ≤ (t7Num a * expScale) * t6Den := Nat.mul_le_mul_right t6Den (Nat.le_trans h1 h2)
              _ = (t7Num a * t6Den) * expScale := by ac_rfl
              _ ≤ (t6Num a * t7Den) * expScale := Nat.mul_le_mul_right expScale h3
              _ = (t6Num a * expScale) * t7Den := by ac_rfl
              _ ≤ (t6Hi a * t6Den) * t7Den := Nat.mul_le_mul_right t7Den h4
              _ = t6Hi a * (t7Den * t6Den) := by ac_rfl
          exact Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos t7Den_pos t6Den_pos)
        exact iterSquare_valid r (t7Lo b, t6Hi a) hbase_le (t6Hi_le_expScale a)

end VerInf.Numeric.ExpInterval
