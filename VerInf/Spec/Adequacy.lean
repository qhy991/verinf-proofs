import VerInf.Spec.AttentionPulse
import VerInf.Spec.RmsRow

/-! Challenge a predicate with one known good observation and one fault.
The verdict concerns this pair only. Both samples are mandatory. -/
namespace VerInf.Spec.Adequacy
open VerInf.Binary

inductive Verdict where
  | distinguishes
  | acceptsFault
  | rejectsBoth
  | reversed
deriving DecidableEq

def challenge {α : Type} (accept : α → Bool) (reference fault : α) : Verdict :=
  match accept reference, accept fault with
  | true, false => .distinguishes
  | true, true => .acceptsFault
  | false, false => .rejectsBoth
  | false, true => .reversed

theorem distinguishes_iff {α : Type} (accept : α → Bool) (good bad : α) :
    challenge accept good bad = .distinguishes ↔ accept good = true ∧ accept bad = false := by
  unfold challenge
  cases accept good <;> cases accept bad <;> decide

/-- Exact comparison of a BF16 word to 1/d with absolute tolerance a/b. -/
def absolute (d a b w : Nat) : Bool :=
  finite32 (w * 65536) && decide (0 < d ∧ 0 < b ∧
    b * (decode32 (w * 65536) * (d : Int) - 2^149).natAbs ≤ a * d * 2^149)

theorem zero_iff (d a b : Nat) (hd : 0 < d) (hb : 0 < b) :
    absolute d a b 0 = true ↔ b ≤ a * d := by
  have h0 : decode32 (0 * 65536) = 0 := by decide
  have hf : finite32 (0 * 65536) = true := by decide
  have scale : (2^149 : Int).natAbs = 2^149 := by decide +kernel
  simp only [absolute, hf, Bool.true_and, decide_eq_true_eq, hd, hb, true_and,
    h0, Int.zero_mul, Int.zero_sub, Int.natAbs_neg, scale]
  exact Nat.mul_le_mul_right_iff (by decide : 0 < 2^149)

/-- Single-column FP16 RMSNorm, weight +1 and FP32 epsilon 1e-6. -/
def rms (x y : Nat) : Bool :=
  let col := (x, 0x3c00, y)
  RmsRow.outputOK 1 (RmsRow.denominator [col] 0x358637bd) col

theorem rms_iff (x y : Nat) :
    rms x y = true ↔ RmsRow.Matches [(x, 0x3c00, y)] 0x358637bd := by
  rw [RmsRow.matches_iff _ (by simp) (by decide +kernel) (by decide +kernel)]
  simp [rms]

/-- A zero-initialized buffer reads zero even when a store was skipped. -/
def readback (store : Option Nat) := rms 0 (store.getD 0)

def required (store : Option Nat) := store.isSome && readback store

end VerInf.Spec.Adequacy
