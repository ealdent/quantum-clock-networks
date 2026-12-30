import TorusShellSlice

/-! # Sharp cylinder estimates on the complete occupation Hilbert space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Function
variable {ι : Type} [DecidableEq ι]

def prob (x : Fock ι) (E : Set (ι → ℂ)) := ∫ y in E, ‖analyze ι x y‖^2 ∂law ι

theorem integrable_sq (x : Fock ι) : Integrable (fun y => ‖analyze ι x y‖^2) (law ι) := by
  simpa only [one_mul] using diagonal_integrable (fun _ : ι → ℂ => 1) measurable_const
    (C:=1) (by simp) x

theorem prob_cont {E : Set (ι → ℂ)} (he : MeasurableSet E) :
    Continuous (fun x : Fock ι => prob x E) := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator he
  have hC : ∀ y, |f y| ≤ 1 := by intro y; simp [f,indicator]; split <;> norm_num
  have hu : (fun x : Fock ι => prob x E) =
      fun x => (⟪x,operator f hf hC x⟫_ℂ).re := by
    funext x
    rw [prob,← integral_indicator he,diagonal,Complex.ofReal_re]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [f,indicator]
  rw [hu]
  exact Complex.continuous_re.comp (continuous_id.inner (operator f hf hC).continuous)

theorem prob_nonneg (x : Fock ι) (E : Set (ι → ℂ)) : 0 ≤ prob x E :=
  integral_nonneg fun _ => sq_nonneg _

theorem prob_mono (x : Fock ι) {E F : Set (ι → ℂ)} (he : E ⊆ F) :
    prob x E ≤ prob x F :=
  setIntegral_mono_set (integrable_sq x).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall he)

open Bargmann (mono)

private theorem mono_polynomial (i : ι) (y : ι → ℂ) (μ : Multiset ι) :
    ∃ P : Polynomial ℂ, ∀ z, mono μ (update y i z) = P.eval z := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨1,fun z => by simp⟩
  | cons j μ ih =>
    obtain ⟨P,hP⟩ := ih
    by_cases h : j = i
    · subst j
      exact ⟨Polynomial.X * P,fun z => by simp [Bargmann.mono_cons,hP]⟩
    exact ⟨Polynomial.C (y j) * P,fun z => by simp [Bargmann.mono_cons,hP,h]⟩

private theorem finite_polynomial (v : Multiset ι → ℂ) (t : Finset (Multiset ι)) :
    SlicePoly (fun y => ‖∑ μ ∈ t, v μ * conj (coeff μ y)‖^2) := by
  intro i y
  choose P hP using mono_polynomial i y
  refine ⟨∑ μ ∈ t, Polynomial.C (conj (v μ) / (Real.sqrt (factorials μ) : ℂ)) * P μ,fun z => ?_⟩
  dsimp only
  rw [← Complex.norm_conj (∑ μ ∈ t, v μ * conj (coeff μ (update y i z)))]
  simp only [map_sum,map_mul,starRingEnd_apply,star_star,coeff,hP,
    Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem finite_ae (v : Multiset ι → ℂ) (t : Finset (Multiset ι)) :
    ∀ᵐ y ∂law ι, analyze ι (∑ μ ∈ t, v μ • basis ι μ) y =
      ∑ μ ∈ t, v μ * conj (coeff μ y) := by
  simp only [map_sum,map_smul,analyze_basis]
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (law ι)] with z hz
    rw [Finset.sum_empty]
    exact hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (v i • mode i) (∑ μ ∈ s, v μ • mode μ),
      Lp.coeFn_smul (v i) (mode i), mode_ae i] with z h he hs hp
    simp only [he,Pi.add_apply,hs,Pi.smul_apply,hp,h,smul_eq_mul]

#print axioms prob_cont


/-- Conditioning inequality for an arbitrary vector on the full occupation space.
Neither factorization of the vector nor independence of outcomes is assumed. -/
theorem conditional (x : Fock ι) (i : ι) {E : Set (ι → ℂ)} (he : MeasurableSet E)
    (he' : ∀ y z, update y i z ∈ E ↔ y ∈ E)
    {c : (ι → ℂ) → ℂ} (hc : Measurable c) (hc' : ∀ y z, c (update y i z) = c y)
    {r : ℝ} (hr : 0 ≤ r) :
    prob x (E ∩ tube i c r) ≤ (1 - Real.exp (-r^2)) * prob x E := by
  let v := (basis ι).repr x
  let q := fun t : Finset (Multiset ι) => ∑ μ ∈ t, v μ • basis ι μ
  have hq : Tendsto q atTop (𝓝 x) := (basis ι).hasSum_repr x
  refine le_of_tendsto_of_tendsto ((prob_cont (he.inter
      (tube_meas i hc r))).continuousAt.tendsto.comp hq)
    (((prob_cont he).continuousAt.tendsto.comp hq).const_mul _) ?_
  refine Eventually.of_forall fun t => ?_
  let g := fun y => ‖∑ μ ∈ t, v μ * conj (coeff μ y)‖^2
  have ha : (fun y => ‖analyze ι (q t) y‖^2) =ᵐ[law ι] g := by
    filter_upwards [finite_ae v t] with y hy
    exact congrArg (fun z : ℂ => ‖z‖^2) hy
  have heq (F : Set (ι → ℂ)) : prob (q t) F = ∫ y in F, g y ∂law ι :=
    integral_congr_ae (ae_restrict_of_ae ha)
  change prob (q t) (E ∩ tube i c r) ≤ _ * prob (q t) E
  rw [heq,heq]
  exact slice i he he' hc hc' hr ((integrable_sq _).congr ha) (finite_polynomial v t)

#print axioms conditional

end ADM.Quantum.AntiWick.Infinite.Shell
