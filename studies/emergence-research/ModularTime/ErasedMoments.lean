import ModularTime.ParityReadout
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

open Filter Topology

/-- The recorded datum is the expected parity of a batch of independent
draws. All mixtures here are ordinary probabilities. -/
def Erased (A : Lab J H) (B : Lab J K) : Prop :=
  ∀ (p : J → ℝ), (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
    ∀ n : ℕ, n ≤ 4 → A.batch p n A.g = B.batch p n B.g

namespace Lab
variable (A : Lab J H)

theorem batch_scale (p : J → ℝ) (t : ℝ) (n : ℕ) (x : H) :
    A.batch (t • p) n x = t^n * A.batch p n x := by
  induction n generalizing x with
  | zero => simp [batch]
  | succ n ih =>
    simp only [batch,Pi.smul_apply,smul_eq_mul,ih,pow_succ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem batch_analytic (n : ℕ) :
    AnalyticOnNhd ℝ (fun p : J → ℝ => A.batch p n A.g) univ := by
  let S : (J → ℝ) →ₗ[ℝ] (H →L[ℝ] H) :=
    ⟨⟨A.signs,A.signs_add⟩,fun t p => A.signs_mul p t⟩
  let V : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ A.g).comp
    (ContinuousLinearMap.apply ℝ H A.g)
  simp only [batch_formula]
  exact (V.analyticOnNhd univ).comp ((S.toContinuousLinearMap.analyticOnNhd univ).pow n)
    (mapsTo_univ _ _)

theorem from_signs [DecidableEq J] (e : J) (d : ∀ x, A.P e x = x) (q : J → ℝ) :
    A.signs ((1/2:ℝ) • (q + (∑ i, q i) • (Pi.single e 1 : J → ℝ))) = A.test q := by
  rw [A.signs_mul,A.signs_add,A.signs_mul]
  have b : A.P e = ContinuousLinearMap.id ℝ H := ContinuousLinearMap.ext d
  simp only [signs,A.at_one,b,Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true,
             one_smul,two_smul]
  module
end Lab

variable {A : Lab J H} {B : Lab J K}
namespace Erased
variable (h : Erased A B)
include h

theorem extend_mix [Nonempty J] (q : J → ℝ) (n : ℕ) (k : n ≤ 4) :
    A.batch q n A.g = B.batch q n B.g := by
  refine congrFun ((A.batch_analytic n).eq_of_eventuallyEq (B.batch_analytic n)
    (z₀ := fun _ => (1:ℝ)) ?_) q
  have pos : ∀ᶠ p : J → ℝ in 𝓝 (fun _ => (1:ℝ)), ∀ j, 0 < p j := by
    rw [Filter.eventually_all]
    intro j
    exact (continuous_apply j).continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [pos] with p hp
  let t := ∑ j, p j
  have ht : 0 < t := Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty
  have hh := h (t⁻¹ • p) (fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hp j).le)
    (by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]; exact inv_mul_cancel₀ ht.ne') n k
  rw [Lab.batch_scale,Lab.batch_scale] at hh
  exact mul_left_cancel₀ (by positivity) hh

theorem power [DecidableEq J] (e : J) (l : ∀ x, A.P e x = x)
    (r : ∀ x, B.P e x = x) (q : J → ℝ) (n : ℕ) (k : n ≤ 4) :
    ⟪A.g,(A.test q ^ n) A.g⟫_ℝ = ⟪B.g,(B.test q ^ n) B.g⟫_ℝ := by
  letI : Nonempty J := ⟨e⟩
  have p := h.extend_mix ((1/2:ℝ) • (q + (∑ i, q i) • (Pi.single e 1 : J → ℝ))) n k
  rw [Lab.batch_formula,Lab.batch_formula,A.from_signs e l,B.from_signs e r] at p
  exact p

theorem moments [DecidableEq J] (e : J) (l : ∀ x, A.P e x = x)
    (r : ∀ x, B.P e x = x) (unit : ‖A.g‖ = ‖B.g‖) : Moments A B := by
  refine ⟨unit,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · simpa only [Lab.one,pow_one] using h.power e l r x 1 (by decide)
  · have p := h.power e l r x 2 (by decide)
    rw [sq,sq] at p
    change ⟪A.g,A.test x (A.test x A.g)⟫_ℝ = ⟪B.g,B.test x (B.test x B.g)⟫_ℝ at p
    rw [← A.test_sym,← B.test_sym,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at p
    exact p
  · have p := h.power e l r x 3 (by decide)
    rw [show 3 = 2+1 from rfl,pow_succ' (A.test x) 2,pow_succ' (B.test x) 2,sq,sq] at p
    change ⟪A.g,A.test x (A.test x (A.test x A.g))⟫_ℝ =
      ⟪B.g,B.test x (B.test x (B.test x B.g))⟫_ℝ at p
    rw [← A.test_sym,← B.test_sym] at p
    exact p
  · have p := h.power e l r x 4 (by decide)
    simp only [show 4 = 2+2 from rfl,pow_add,sq] at p
    change ⟪A.g,A.test x (A.test x (A.test x (A.test x A.g)))⟫_ℝ =
      ⟪B.g,B.test x (B.test x (B.test x (B.test x B.g)))⟫_ℝ at p
    rw [← A.test_sym,← A.test_sym,← B.test_sym,← B.test_sym,real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at p
    exact p
end Erased

end ModularTime.Three
