import VerInf.Numeric.Binary
import VerInf.Spec.Attention

namespace VerInf.Spec.AttentionPulse
open VerInf.Binary VerInf.Spec.Attention

/-- One observation is (positive mass, shift, observed bfloat16 word).
BF16 widens exactly to binary32 by appending 16 zero bits. -/
abbrev Sample := Nat × Nat × Nat

def valid (x : Sample) : Bool :=
  let (d,s,w) := x
  let n := 2^s
  let q := significand n d
  decide (0 < d ∧ 128*d ≤ n ∧ n < 256*d ∧ s ≤ 133 ∧ 128 ≤ q ∧ q ≤ 256 ∧
    w = (134-s)*128 + (q-128) ∧ w < 32768 ∧ finite32 (w*65536) = true ∧
    decode32 (w*65536) * (n : Int) = (q : Int) * (2^149 : Int))

def accurate (x : Sample) : Prop :=
  let (d,_,w) := x
  let y := decode32 (w*65536)
  0 < d ∧ 0 < w ∧ w < 32768 ∧ finite32 (w*65536) = true ∧
    256 * (y * (d : Int) - 2^149).natAbs ≤ 2^149

theorem relative {x : Sample} (h : valid x = true) : accurate x := by
  obtain ⟨d, s, w⟩ := x
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hd, lo, _, hs, _, _, word, hw, hf, eq⟩ := h
  refine ⟨hd, by omega, hw, hf, ?_⟩
  let n := 2^s
  let q := significand n d
  let y := decode32 (w*65536)
  let scale : Int := 2^149
  have err : 256 * (((q*d : Nat) : Int) - (n : Int)).natAbs ≤ n := by
    have half := (nearest_even n d hd).1
    change 128*d ≤ n at lo
    dsimp only [q]
    omega
  have equality : (y * (d : Int) - scale) * (n : Int) =
      (((q*d : Nat) : Int) - (n : Int)) * scale := by
    rw [Int.sub_mul, Int.mul_right_comm, show y * (n : Int) = (q : Int) * scale from eq,
        Int.sub_mul, Int.ofNat_mul, Int.mul_right_comm, Int.mul_comm scale]
  have abs := congrArg Int.natAbs equality
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat] at abs
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hscl : scale.natAbs = 2^149 := by
    unfold scale
    rw [← Int.natAbs_ofNat (2^149), Int.natCast_pow]
    rfl
  rw [← hscl]
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc, abs, ← Nat.mul_assoc, Nat.mul_comm scale.natAbs]
  exact Nat.mul_le_mul_right _ err

theorem missing_stays_distinct {nq nk tm tn b i j s w : Nat}
    {blocks : VerInf.Spec.CausalBlocks.Blocks} (lost : LostKey nq nk tm tn b blocks i j)
    (ok : valid (i + nk + 1 - nq, s, w) = true) :
    uniformParts j (VerInf.Spec.CausalBlocks.keys nq nk i) = (1, i + nk + 1 - nq) ∧
    0 < w ∧ accurate (i + nk + 1 - nq, s, w) :=
  ⟨lost.uniform, (relative ok).2.1, relative ok⟩

/-- Query, shift and observed word. The mass comes from the causal mask,
independent of the program's sparse list. -/
def rowCheck (nq nk key : Nat) (x : Sample) : Bool :=
  let (i,s,w) := x
  decide (i < nq ∧ key < nk) &&
    if key + nq ≤ i + nk then valid (i + nk + 1 - nq, s, w) else w == 0

theorem rows (nq nk key : Nat) (xs : List Sample)
    (ok : xs.all (rowCheck nq nk key) = true) :
    ∀ x ∈ xs, let (i,s,w) := x
              i < nq ∧ key < nk ∧
                if key + nq ≤ i + nk then accurate (i + nk + 1 - nq, s, w) else w = 0 := by
  rintro ⟨i,s,w⟩ mem
  have h := List.all_eq_true.mp ok _ mem
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  split <;> rename_i visible
  · exact relative (by simpa [visible] using h.2)
  · simpa [visible] using h.2

end VerInf.Spec.AttentionPulse
