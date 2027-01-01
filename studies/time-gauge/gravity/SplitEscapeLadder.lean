import SplitEscapeScalar
import SplitGaussianPulseBase

/-! # Gaussian moments give triangular limits of Hermite against power vectors -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}

def coeff (V : ℝ) (k : ℕ) : ℂ := ((k:ℂ)+1) * V

theorem real_coeff (V : ℝ) (k : ℕ) : conj (coeff V k) = coeff V k := by simp [coeff]

def rung (T : Op β κ) (V : ℝ) (u : Poly β κ) : ℕ → Poly β κ
  | 0 => u
  | 1 => T u
  | k+2 => T (rung T V u (k+1)) - coeff V k • rung T V u k

theorem left_sub (a b c : Poly β κ) : gram (a-b) c = gram a c - gram b c := by
  rw [eq_sub_iff_add_eq,←gram_add_left,sub_add_cancel]

theorem right_sub (a b c : Poly β κ) : gram a (b-c) = gram a b - gram a c := by
  rw [eq_sub_iff_add_eq,←gram_add_right,sub_add_cancel]

theorem mixed (h : GaussianMoments B V) (hs : Energy.Symmetric B) (u : Poly β κ) (k m : ℕ) :
    Tendsto (fun j => gram (rung (B j) V u k) (((B j)^m) u)) atTop
      (𝓝 (G V k m * gram u u)) := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero => exact h m u u
  | one =>
    rw [G_one]
    refine (h (m+1) u u).congr' (Eventually.of_forall fun j => ?_)
    rw [pow_succ',Module.End.mul_apply,←hs j]
    rfl
  | more k ih ih' =>
    rw [G_step,sub_mul,mul_assoc]
    refine ((ih' (m+1)).sub ((ih m).const_mul (coeff V k))).congr'
      (Eventually.of_forall fun j => ?_)
    simp only [rung,left_sub,gram_smul_left,real_coeff,hs j,pow_succ',Module.End.mul_apply]

#print axioms real_coeff
#print axioms left_sub
#print axioms right_sub
#print axioms mixed

end ADM.Split.Escape
