import Adjoined
import Applied
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/- **Powers of the size of an observable.** From the bounded operator `(1 + |X|²)⁻¹` one gets every power of `|X|`, with the values of `|X|` kept between `1/Λ` and `Λ`. On a state on which `X` acts nearly like a number, these operators act nearly like the power of its size. -/
namespace Paced
open Swaps Mirror Weave Entries Glide Evolve Faithful Adjoined Applied Regained
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- The size of `X` from the value of `(1 + |X|²)⁻¹`, kept between `1/Λ` and `Λ`. -/
noncomputable def extent (Λ x : ℝ) : ℝ := √((max (min x (1 + Λ⁻¹ ^ 2)⁻¹) (1 + Λ ^ 2)⁻¹)⁻¹ - 1)

section extent
variable {Λ : ℝ} (Λ1 : 1 ≤ Λ)
include Λ1

theorem kept (x : ℝ) : (1 + Λ ^ 2)⁻¹ ≤ max (min x (1 + Λ⁻¹ ^ 2)⁻¹) (1 + Λ ^ 2)⁻¹ ∧ max (min x (1 + Λ⁻¹ ^ 2)⁻¹) (1 + Λ ^ 2)⁻¹ ≤ (1 + Λ⁻¹ ^ 2)⁻¹ := by
  have a : Λ⁻¹ ≤ Λ := (inv_le_one_of_one_le₀ Λ1).trans Λ1
  have b : 0 ≤ Λ⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) (inv_anti₀ (by positivity) ?_)⟩
  have := pow_le_pow_left₀ b a 2
  linarith

theorem extent_pos (x : ℝ) : Λ⁻¹ ≤ extent Λ x := by
  have k := (kept Λ1 x).2
  have p : 0 < max (min x (1 + Λ⁻¹ ^ 2)⁻¹) (1 + Λ ^ 2)⁻¹ := lt_of_lt_of_le (by positivity) (kept Λ1 x).1
  refine Real.le_sqrt_of_sq_le ?_
  have := (le_inv_comm₀ p (by positivity)).mp k
  linarith

theorem extent_continuous : Continuous (extent Λ) := by
  refine Real.continuous_sqrt.comp (Continuous.sub (Continuous.inv₀ (by fun_prop) fun x => ?_) continuous_const)
  exact (lt_of_lt_of_le (by positivity) (kept Λ1 x).1).ne'

theorem extent_value {s : ℝ} (h1 : Λ⁻¹ ≤ s) (h2 : s ≤ Λ) : extent Λ (1 + s ^ 2)⁻¹ = s := by
  have b : 0 < Λ⁻¹ := inv_pos.mpr (by linarith)
  have s0 : 0 < s := b.trans_le h1
  have a := pow_le_pow_left₀ b.le h1 2
  have c := pow_le_pow_left₀ s0.le h2 2
  rw [extent, min_eq_left (inv_anti₀ (by positivity) (by linarith)), max_eq_left (inv_anti₀ (by positivity) (by linarith)), inv_inv, add_sub_cancel_left, Real.sqrt_sq s0.le]

theorem power_continuous (p : ℝ) : Continuous fun x => ((extent Λ x ^ p : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((extent_continuous Λ1).rpow_const fun x => Or.inl (lt_of_lt_of_le (inv_pos.mpr (by linarith)) (extent_pos Λ1 x)).ne')
end extent

/-- **Operators that act nearly like a number** on the states `u`, with a common bound for all scales. -/
structure Steady (u : ℝ → Waves) (A : ℝ → Space →L[ℂ] Space) (a : ℂ) : Prop where
  bounded : ∃ M, ∀ c, ‖A c‖ ≤ M
  acts : (fun c => A c (into (u c)) - a • into (u c)) =o[atTop] fun c => into (u c)

theorem Steady.comp {u : ℝ → Waves} {A B : ℝ → Space →L[ℂ] Space} {a b : ℂ} (hA : Steady u A a) (hB : Steady u B b) : Steady u (fun c => A c ∘L B c) (a * b) := by
  obtain ⟨M, hM⟩ := hA.bounded
  obtain ⟨N, hN⟩ := hB.bounded
  refine ⟨⟨M * N, fun c => ((A c).opNorm_comp_le (B c)).trans (mul_le_mul (hM c) (hN c) (norm_nonneg _) ((norm_nonneg _).trans (hM c)))⟩, ?_⟩
  have one : (fun c => A c (B c (into (u c)) - b • into (u c))) =o[atTop] fun c => into (u c) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound M (Eventually.of_forall fun c => (A c).le_of_opNorm_le (hM c) _)) hB.acts
  refine (one.add (hA.acts.const_smul_left b)).congr_left fun c => ?_
  simp only [Pi.smul_apply, map_sub, map_smul, ContinuousLinearMap.comp_apply, smul_sub, smul_smul, mul_comm a b]
  abel

/-- A power of the size of an observable. -/
noncomputable def power (p Λ : ℝ) (X : Waves →ₗ[ℂ] Space) : Space →L[ℂ] Space := apply (fun x => ((extent Λ x ^ p : ℝ) : ℂ)) (Reciprocal.under into X)

theorem under_short (X : Waves →ₗ[ℂ] Space) : ‖Reciprocal.under into X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by rw [one_mul]; exact Reciprocal.under_norm into X h

/-- A function with real values gives a symmetric operator. -/
theorem power_self (p Λ : ℝ) (X : Waves →ₗ[ℂ] Space) : IsSelfAdjoint (power p Λ X) := by
  rw [IsSelfAdjoint, power, apply, ← cfc_star]
  exact congrArg (fun f => cfc f _) (funext fun z => Complex.conj_ofReal _)

theorem power_steady {u : ℝ → Waves} {X Y : ℝ → Waves →ₗ[ℂ] Space} {z : ℂ} (h : Sharp u X Y z) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (h1 : Λ⁻¹ ≤ ‖z‖) (h2 : ‖z‖ ≤ Λ) (p : ℝ) : Steady u (fun c => power p Λ (X c)) ((‖z‖ ^ p : ℝ) : ℂ) := by
  have cf := power_continuous Λ1 p
  constructor
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cf.continuousOn
    refine ⟨max M 0, fun c => norm_cfc_le (le_max_right _ _) fun w hw => ?_⟩
    exact (hM _ (values (Reciprocal.under_self into (X c)) (under_short _) hw).2).trans (le_max_left _ _)
  · have x1 : |(1 + ‖z‖ ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖z‖])
    have := little cf (fun c => Reciprocal.under_self into (X c)) (fun c => under_short (X c)) x1 h.under
    rwa [extent_value Λ1 h1 h2] at this

#print axioms kept
#print axioms extent_pos
#print axioms extent_continuous
#print axioms extent_value
#print axioms power_continuous
#print axioms Steady.comp
#print axioms under_short
#print axioms power_self
#print axioms power_steady
end Paced
