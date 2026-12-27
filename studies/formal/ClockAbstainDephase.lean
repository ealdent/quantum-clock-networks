import Formal.ClockAbstainPure

/-!
Attenuate every off-diagonal entry by a common factor.
The ordinary decision advantage decreases quadratically.
The exact conclusive rate drops immediately to zero,
including for arbitrarily weak dephasing.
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

variable {a : ℝ}

def fade (a : ℝ) (ρ : Mat Z) :=
  a • ρ + (1-a) • Matrix.diagonal (fun i => ρ i i)

omit [Fintype Z] in
theorem diag (a : ℝ) (ρ : Mat Z) (i : Z) : fade a ρ i i = ρ i i := by
  simp only [fade,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,Complex.real_smul,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

omit [Fintype Z] in
theorem off (a : ℝ) (ρ : Mat Z) (b : i ≠ j) : fade a ρ i j = (a:ℂ)*ρ i j := by
  simp [fade,Matrix.diagonal_apply_ne _ b,Complex.real_smul]

open scoped ComplexOrder in
theorem source (h : State ρ) (b : 0 ≤ a) (c : a ≤ 1) : State (fade a ρ) := by
  constructor
  · have g : (Matrix.diagonal (fun i => ρ i i)).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      change (0:ℂ) ≤ ρ i i
      rw [(Frozen.diagonal h i).1]
      exact Complex.nonneg_iff.mpr ⟨(Frozen.diagonal h i).2,rfl⟩
    exact (h.positive.smul b).add (g.smul (sub_nonneg.mpr c))
  rw [← h.normalized]
  simp only [Matrix.trace,Matrix.diag_apply,diag]

omit [Fintype Z] in
theorem stationary (g : ExchangeRead.Stationary H ρ) (a : ℝ) :
    ExchangeRead.Stationary H (fade a ρ) := by
  intro i j p
  by_cases e : i=j
  · rw [e]
  rw [off a ρ e] at p
  exact g i j (right_ne_zero_of_mul p)

theorem attenuated (a : ℝ) (ρ : Mat Z) (F : Z → ℝ) (s : ℝ) :
    contrast F (fade a ρ) s = a^2 * contrast F ρ s := by
  rw [ExchangeRead.contrast,ExchangeRead.contrast,mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases g : i=j
  · simp [ExchangeRead.signal,angle,g]
  simp only [ExchangeRead.signal,off a ρ g,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  ring

theorem fragile (h : State ρ) (b : 0 ≤ a) (c : a < 1) (F : Z → ℝ) (s : ℝ) :
    rate F (fade a ρ) s = 0 := by
  have v := source h b c.le
  refine le_antisymm (le_of_not_gt ?_) (sum_nonneg (fun x _ => nn v F s x))
  intro g
  obtain ⟨i,j,z,p,r⟩ := (positive v F s).mp g
  have u : i ≠ j := fun e => r (by simp [angle,e])
  rw [off a ρ u] at z p
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Frozen.pop,Frozen.pop,diag,diag] at p
  have l : a^2 < 1 := by nlinarith
  have m := mul_lt_mul_of_pos_right l
    (sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_mul z)))
  rw [p,one_mul] at m
  exact m.not_ge (Frozen.cauchy h i j)

end ClockNetwork.Abstain
