import TorusShellLaw

/-! # An unexcited mode has its exact vacuum marginal after projection -/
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

def Vacant (x : Fock ι) (i : ι) := ∀ μ : Multiset ι, i ∈ μ → x μ = 0

private theorem coeff_update {μ : Multiset ι} {i : ι} (hi : i ∉ μ)
    (y : ι → ℂ) (z : ℂ) : coeff μ (update y i z) = coeff μ y := by
  have he : Bargmann.mono μ (update y i z) = Bargmann.mono μ y := by
    induction μ using Multiset.induction_on with
    | empty => rfl
    | cons j μ ih =>
      obtain ⟨hj,ht⟩ := not_or.mp (mt Multiset.mem_cons.mpr hi)
      rw [Bargmann.mono_cons,Bargmann.mono_cons,ih ht,update_of_ne (Ne.symm hj)]
  rw [coeff,coeff,he]

private theorem Vacant.finite_repr {x : Fock ι} {i : ι} (hx : Vacant x i)
    (F : Finset (Multiset ι)) :
    ∃ g : (ι → ℂ) → ℂ,
      ((fun y => analyze ι (∑ μ ∈ F, x μ • basis ι μ) y) =ᵐ[law ι] g) ∧
      ∀ y z, g (update y i z) = g y := by
  simp only [map_sum,map_smul,analyze_basis]
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => 0,Lp.coeFn_zero ℂ 2 (law ι),fun _ _ => rfl⟩
  | @insert μ F hm ih =>
    obtain ⟨f,hf,he⟩ := ih
    rw [Finset.sum_insert hm]
    refine ⟨fun y => x μ * conj (coeff μ y) + f y,?_,?_⟩
    · filter_upwards [hf,Lp.coeFn_add (x μ • mode μ) (∑ ν ∈ F, x ν • mode ν),
        Lp.coeFn_smul (x μ) (mode μ),mode_ae μ] with y h he' hs hp
      simp only [he',Pi.add_apply,hs,Pi.smul_apply,hp,h,smul_eq_mul]
    intro y z
    dsimp only
    rw [he]
    by_cases hi : i ∈ μ
    · rw [hx μ hi,zero_mul,zero_mul]
    rw [coeff_update hi]

private theorem constant_fiber {g : (ι → ℂ) → ℝ} (i : ι) (hg : Integrable g (law ι))
    (he : ∀ y z, g (update y i z) = g y) {D : Set ℂ} (hd : MeasurableSet D) :
    (∫ y in {y | y i ∈ D}, g y ∂law ι) = plane.real D * ∫ y, g y ∂law ι := by
  have hm : MeasurableSet {y : ι → ℂ | y i ∈ D} := measurable_pi_apply i hd
  rw [← integral_indicator hm,resample_integral i (hg.indicator hm),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hh (z : ℂ) : {y : ι → ℂ | y i ∈ D}.indicator g (update y i z) =
      D.indicator (fun _ => g y) z := by
    by_cases h : z ∈ D
    · have h' : update y i z ∈ {v : ι → ℂ | v i ∈ D} := by
        change update y i z i ∈ D
        rw [update_self]
        exact h
      rw [indicator_of_mem h',indicator_of_mem h,he]
    have h' : update y i z ∉ {v : ι → ℂ | v i ∈ D} := by
      change update y i z i ∉ D
      rw [update_self]
      exact h
    rw [indicator_of_notMem h',indicator_of_notMem h]
  simp_rw [hh]
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul]

theorem Vacant.marginal {x : Fock ι} {i : ι} (hx : Vacant x i)
    {D : Set ℂ} (hd : MeasurableSet D) :
    prob x {y | y i ∈ D} = plane.real D * ‖x‖^2 := by
  let q := fun F : Finset (Multiset ι) => ∑ μ ∈ F, x μ • basis ι μ
  have hq : Tendsto q atTop (𝓝 x) := (basis ι).hasSum_repr x
  have hm : MeasurableSet {y : ι → ℂ | y i ∈ D} := measurable_pi_apply i hd
  refine tendsto_nhds_unique ((prob_cont hm).continuousAt.tendsto.comp hq)
    (((hq.norm.pow 2).const_mul (plane.real D)).congr' (Eventually.of_forall fun F => ?_))
  obtain ⟨g,ha,he⟩ := hx.finite_repr F
  have heq : (fun y => ‖analyze ι (q F) y‖^2) =ᵐ[law ι] fun y => ‖g y‖^2 := by
    filter_upwards [ha] with y hy using congrArg (fun z : ℂ => ‖z‖^2) hy
  change _ * ‖q F‖^2 = prob (q F) _
  rw [prob,← resolution_sq,integral_congr_ae heq,
    integral_congr_ae (ae_restrict_of_ae heq),constant_fiber i ((integrable_sq _).congr heq)
      (fun y z => by rw [he]) hd]

#print axioms Vacant.marginal

end ADM.Quantum.AntiWick.Infinite.Shell
