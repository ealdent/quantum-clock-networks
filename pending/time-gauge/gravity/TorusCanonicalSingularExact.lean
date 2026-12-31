import TorusCanonicalSingularPair

/-! Exact factorization of the finite pair-vacuum probability, with
arbitrary spectators in the neutral Hilbert space. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

variable {a b : ℂ}
private def twin (i : Site) (μ : AllOcc) := left i ::ₘ right i ::ₘ μ

private theorem twin_mono (hi : i ∉ S) (μ : AllOcc) :
    twin i μ ∈ quiet S ↔ μ ∈ quiet S := by
  refine ⟨fun h j hj d hd => h j hj d (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hd)),
    fun h j hj d => ?_⟩
  have hj' : j ≠ i := fun he => hi (he ▸ hj)
  simp [twin,left,right,hj',h j hj d]

private def part (S : Finset Site) (v : ↥neutral) (μ : AllOcc) :=
  if μ ∈ quiet S then ‖v.val μ‖^2 else 0

private theorem sum_part (S : Finset Site) (v : ↥neutral) :
    HasSum (part S v) (‖clear S v‖^2) := by
  refine (Pair.Escape.mass_sum (clear S v)).congr_fun fun μ => ?_
  simp only [part,clear,Pair.Escape.project_apply]
  split <;> simp

private theorem only_twin (h : Equations i a b v.val) (hv : regular v.val)
    (ha : a ≠ 0) (S : Finset Site) (μ : AllOcc) (hμ : μ ∉ range (twin i)) :
    part S v μ - part (insert i S) v μ = 0 := by
  by_cases hy : v.val μ = 0
  · simp [part,hy]
  have hs := h.support hv ha hy
  have hl : left i ∉ μ := by
    intro h₀
    have h₁ := hs.mp h₀
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem h₀
    have hr : right i ∈ r :=
      (Multiset.mem_cons.mp h₁).resolve_left (Pair.distinct i).symm
    obtain ⟨r',rfl⟩ := Multiset.exists_cons_of_mem hr
    exact hμ ⟨r',rfl⟩
  have hq : μ ∈ quiet {i} := (Singular.quiet_singleton _ _).mpr ⟨hl,mt hs.mpr hl⟩
  have he : μ ∈ quiet (insert i S) ↔ μ ∈ quiet S := by
    refine ⟨fun h j hj => h j (Finset.mem_insert_of_mem hj), fun h j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hq _ (Finset.mem_singleton_self _)
    exact h j hj
  simp only [part,he,sub_self]

theorem Equations.vacancy (h : Equations i a b v.val) (hv : regular v.val)
    (hd : ‖a‖^2 = 1 + ‖b‖^2) (hi : i ∉ S) :
    ‖a‖^2 * ‖clear (insert i S) v‖^2 = ‖clear S v‖^2 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hd
    nlinarith [sq_nonneg ‖b‖]
  have hf : Function.Injective (twin i) := by intro μ ν he; simpa [twin] using he
  have h₁ := (hf.hasSum_iff (only_twin h hv ha S)).mpr
    ((sum_part S v).sub (sum_part (insert i S) v))
  have h₂ : ‖a‖^2 * (‖clear S v‖^2 - ‖clear (insert i S) v‖^2) =
      ‖b‖^2 * ‖clear S v‖^2 := by
    refine (h₁.mul_left _).unique (((sum_part S v).mul_left _).congr_fun fun μ => ?_)
    have ht : twin i μ ∉ quiet (insert i S) :=
      fun hu => hu i (Finset.mem_insert_self _ _) true (Multiset.mem_cons_self _ _)
    simp only [Function.comp_apply,part,if_neg ht,sub_zero,twin_mono hi]
    split
    · have he := congrArg (fun z : ℂ => ‖z‖^2) (eq_neg_of_add_eq_zero_left (h.pair hv μ))
      simpa only [norm_mul,norm_neg,mul_pow,twin] using he
    simp
  linear_combination -h₂ + ‖clear S v‖^2 * hd


/-- Reciprocal pair-vacuum probability. -/
def factor (s c t : ℝ) (i : Site) : ℝ :=
  1 + ((Real.exp t - Real.exp (-t))/2)^2 + (1/(2 * gain s c i))^2

theorem factor_eq (s c t : ℝ) (i : Site) :
    factor s c t i = ‖sendA (-(1/gain s c i)) (-t)‖^2 := by
  rw [(sends _ _).1]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [sendB,factor,-Complex.ofReal_exp]
  ring

theorem exact_product (h : Calibrated s c A t U) (hs : S ⊆ A)
    (hv : regular v.val) (he : ∀ i ∈ S, ∀ (d : Bool) μ, (.inr (i,d) : AllMode) ∈ μ → v.val μ = 0) :
    (∏ i ∈ S, factor s c t i) * ‖clear S (h.good.restrict v)‖^2 = ‖v‖^2 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,one_mul,←Singular.vector_vacancy]
    simp [vacancy,quiet,Pair.Escape.mass_sum (h.good.restrict v) |>.tsum_eq]
  | @insert i S hi ih =>
    have hm := Finset.mem_insert_self i S
    have hl := equations h (hs hm) hv (he i hm)
    have hi' : S ⊆ insert i S := Finset.subset_insert _ _
    rw [Finset.prod_insert hi,mul_comm (factor _ _ _ _),mul_assoc,factor_eq]
    rw [Equations.vacancy (v:=h.good.restrict v) hl ((h.good.domain _).mpr hv) (sends _ _).1 hi]
    exact ih (hi'.trans hs) fun j hj => he _ (hi' hj)

theorem exact_vacuum (h : Calibrated s c A t U) (hs : S ⊆ A) :
    (⟪vacuum,observe h.good.restrict (clear S) vacuum⟫_ℂ).re =
      1 / (∏ i ∈ S, factor s c t i) := by
  have he (i : Site) (_ : i ∈ S) (d : Bool) (μ : AllOcc)
      (hm : (.inr (i,d) : AllMode) ∈ μ) : vacuum.val μ = 0 := by
    have hn : μ ≠ 0 := fun e => Multiset.notMem_zero _ (e ▸ hm)
    change basis AllMode 0 μ = 0
    rw [←basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hn]
  have H := exact_product (v:=vacuum) h hs (regular_basis 0) he
  rw [vacuum_unit,one_pow] at H
  have hp : 0 < ∏ i ∈ S, factor s c t i :=
    Finset.prod_pos fun i _ => by unfold factor; positivity
  rw [observe_apply,← h.good.restrict.inner_map_map vacuum,
    LinearIsometryEquiv.apply_symm_apply,Singular.clear_inner,eq_div_iff hp.ne',mul_comm]
  exact H

theorem single_launch (hc : c ≠ 0) (h : Calibrated s c A 0 U) (hi : i ∈ A) :
    1 - (⟪vacuum,observe h.good.restrict (clear {i}) vacuum⟫_ℂ).re = price s c i := by
  rw [exact_vacuum h (Finset.singleton_subset_iff.mpr hi),Finset.prod_singleton]
  simp only [factor,neg_zero,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,price]
  have h₀ := Pair.gain_ne hc s i
  have h₁ : 0 < 1 + (1 / (2 * gain s c i))^2 := by positivity
  have h₂ : 0 < 1 + 4 * (gain s c i)^2 := by positivity
  field_simp
  ring

#print axioms Equations.vacancy
#print axioms exact_product
#print axioms exact_vacuum
#print axioms single_launch

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
