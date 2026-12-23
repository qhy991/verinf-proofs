import VerInf.Sums

/-! For epsilon `e/q` with `q > 0` and positive denominator, the squared
RMSNorm output at `i` is `numerator n x w q i / denominator n x e q` as an
exact ratio. Its sign comes from `w i * x i`. -/

namespace VerInf.Spec.RmsNorm

def sumSq (n : Nat) (x : Nat → Int) : Int :=
  sumRange n (fun i => x i * x i)

def denominator (n : Nat) (x : Nat → Int) (e q : Int) : Int :=
  (n : Int) * e + q * sumSq n x

def numerator (n : Nat) (x w : Nat → Int) (q : Int) (i : Nat) : Int :=
  (n : Int) * q * (w i * x i) * (w i * x i)

theorem unit_energy (n : Nat) (x : Nat → Int) :
    sumRange n (fun i => numerator n x (fun _ => 1) 1 i) = (n : Int) * sumSq n x := by
  simpa only [numerator, sumSq, Int.mul_one, Int.one_mul, Int.mul_assoc, sumRange_const] using
    sumRange_swap n n (fun i _ => x i * x i)

theorem sumSq_nonneg (n : Nat) (x : Nat → Int) : 0 ≤ sumSq n x := by
  unfold sumSq
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumRange]
    apply Int.add_nonneg ih
    rcases Int.le_total 0 (x n) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem denominator_pos {n : Nat} (x : Nat → Int) {e q : Int}
    (hn : 0 < n) (he : 0 < e) (hq : 0 < q) : 0 < denominator n x e q :=
  Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) he)
    (Int.mul_nonneg (by omega) (sumSq_nonneg n x))

end VerInf.Spec.RmsNorm
