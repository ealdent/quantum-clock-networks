import Formal.ClockAbstainDirect

/-!
Entrywise form, symmetries, and Born trace of the
pairwise construction. The formula also works on a
repeated pair index, where the two terms coincide.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

variable {d : Z × Z → ℝ} {z : Z × Z → ℂ}

theorem cells (d : Z × Z → ℝ) (z : Z × Z → ℂ) (x y : Z × Z) :
    LinearMap.toMatrix' (paired d z) x y =
      (d x:ℂ)*(if x=y then 1 else 0) + z x*(if x.swap=y then 1 else 0) := by
  rw [LinearMap.toMatrix'_apply];rfl

theorem invariant (d : Z × Z → ℝ) (h : ∀ x, z x ≠ 0 → H x.1 = H x.2)
    (u : Z × Z → ℂ) (p : ∀ x, H x.1 = H x.2 → u x = u x.swap) :
    Commute (Matrix.diagonal u) (LinearMap.toMatrix' (paired d z)) := by
  change _ * _ = _ * _
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,cells]
  by_cases a : x=y
  · subst y;rw [mul_comm]
  rw [if_neg a,mul_zero,zero_add]
  by_cases b : z x = 0
  · simp [b]
  by_cases k : x.swap=y
  · subst y
    rw [p x (h x b),mul_comm]
  simp [k]

theorem legal (d : Z × Z → ℝ) (h : ∀ x, z x ≠ 0 → H x.1 = H x.2) :
    Legal H (paired d z) :=
  ⟨invariant d h _ fun _ e => congrArg Complex.ofReal e,
   invariant d h _ fun _ e => congrArg Complex.ofReal e.symm,
   fun _ => invariant d h _ fun _ _ => mul_comm ..⟩

omit [Fintype Z] in
theorem sum_paired (d e : Z × Z → ℝ) (z w : Z × Z → ℂ) :
    paired d z + paired e w = paired (fun x => d x + e x) (fun x => z x + w x) := by
  apply LinearMap.ext
  intro u;funext x
  simp [paired];ring

theorem row (d : Z × Z → ℝ) (z : Z × Z → ℂ) (v : Mat (Z × Z)) (x : Z × Z) :
    (LinearMap.toMatrix' (paired d z) * v) x x =
      (d x:ℂ) * v x x + z x * v x.swap x := by
  rw [Matrix.mul_apply]
  simp only [cells,add_mul,sum_add_distrib,mul_assoc,ite_mul,one_mul,zero_mul,← mul_sum,
    sum_ite_eq,mem_univ,if_true]

theorem born (d : Z × Z → ℝ) (z : Z × Z → ℂ) (h : State ρ) (F : Z → ℝ)
    (t s : ℝ) (f : Bool) :
    BinaryStates.probability (paired d z) (twins F ρ t s f) =
      ∑ x, reading (population ρ x) (strength ρ x) (d x) (z x) (step F s f x) := by
  rw [BinaryStates.probability,Subsingleton.elim
    (fun a b : Z × Z => Classical.propDecidable (a=b)) (inferInstance : DecidableEq (Z × Z)),
    Matrix.trace,Complex.re_sum]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  have p : ToneRead.spin (ToneRead.signed f (angle F s i j)) = step F s f (i,j) := by
    cases f <;> simp [step,wave,ToneRead.signed,ToneRead.conj_spin]
  rw [Matrix.diag_apply,row,ExchangeRead.diagonal,(Frozen.diagonal h i).1,
    (Frozen.diagonal h j).1,show (i,j).swap = (j,i) from rfl,exchange _ h,p]
  simp only [reading,population,strength,Complex.mul_re,Complex.add_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end ClockNetwork.Abstain
