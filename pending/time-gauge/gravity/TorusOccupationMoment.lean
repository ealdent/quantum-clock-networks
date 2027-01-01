import TorusOccupationRaise

/-! # The exact second moment of one Husimi coordinate on full Fock space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {κ : Type} {x : Fock κ} {N : ℝ}

theorem fock_mass (x : Fock κ) : HasSum (fun μ => ‖x μ‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) x

variable [DecidableEq κ] {i : κ}

/-- The extra unit in the Husimi moment comes from the raising coefficient.
The raised vector is constructed in the ambient Fock space, even when x is neutral. -/
theorem exists_raised
    (hm : HasSum (fun μ => (μ.count i : ℝ) * ‖x μ‖^2) N) :
    ∃ y : Fock κ, ‖y‖^2 = ‖x‖^2 + N ∧
      HasSum (fun μ => raised i x μ • mode (i ::ₘ μ)) (analyze κ y) := by
  have h : HasSum (fun μ => ‖raised i x μ‖^2) (‖x‖^2 + N) :=
    ((fock_mass x).add hm).congr_fun fun μ => raised_sq i x μ
  let v : Fock κ := ⟨raised i x,memℓp_gen (by simpa using h.summable)⟩
  have ho : Orthonormal ℂ (fun μ => basis κ (i ::ₘ μ)) :=
    (basis κ).orthonormal.comp (fun μ => i ::ₘ μ) fun _ _ => (Multiset.cons_inj_right i).mp
  let y := ho.orthogonalFamily.linearIsometry v
  refine ⟨y,?_,?_⟩
  · rw [show ‖y‖ = ‖v‖ from ho.orthogonalFamily.linearIsometry.norm_map v]
    exact (fock_mass v).unique h
  · have hy : HasSum (fun μ => raised i x μ • basis κ (i ::ₘ μ)) y :=
      ho.orthogonalFamily.hasSum_linearIsometry v
    exact ((analyze κ).toContinuousLinearMap.hasSum hy).congr_fun fun μ => by
      simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,analyze_basis]

variable [Countable κ]

/-- Two L² limits have a common almost-everywhere convergent subsequence.
This step does not assume a pointwise coherent vector on the infinite product. -/
theorem raised_analyze_ae {y : Fock κ}
    (hy : HasSum (fun μ => raised i x μ • mode (i ::ₘ μ)) (analyze κ y)) :
    ∀ᵐ z ∂law κ, analyze κ y z = conj (z i) * analyze κ x z := by
  have ht : Tendsto (fun s : Finset (Multiset κ) => ∑ μ ∈ s, x μ • mode μ)
      atTop (𝓝 (analyze κ x)) := analyze_sum x
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  obtain ⟨n,hn,hf⟩ := (tendstoInMeasure_of_tendsto_Lp (hy.comp hs)).exists_seq_tendsto_ae
  filter_upwards [he,hf,ae_all_iff.mpr (fun k => raised_partial_ae i x (s (n k)))]
    with z hx hz hh
  exact tendsto_nhds_unique hz (((hx.comp hn.tendsto_atTop).const_mul (conj (z i))).congr
    fun k => (hh k).symm)

/-- Exact Husimi moment for a mode of finite mean occupation, with no
assumptions on any other mode or on the total particle number. -/
theorem mode_moment
    (hm : HasSum (fun μ => (μ.count i : ℝ) * ‖x μ‖^2) N) :
    Integrable (fun z => ‖z i‖^2 * ‖analyze κ x z‖^2) (law κ) ∧
    (∫ z, ‖z i‖^2 * ‖analyze κ x z‖^2 ∂law κ) = ‖x‖^2 + N := by
  obtain ⟨y,hn,hy⟩ := exists_raised hm
  have he : (fun z => ‖analyze κ y z‖^2) =ᵐ[law κ]
      (fun z => ‖z i‖^2 * ‖analyze κ x z‖^2) := by
    filter_upwards [raised_analyze_ae hy] with z hz
    rw [hz,norm_mul,Complex.norm_conj,mul_pow]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (analyze κ y))).mp
    (Lp.memLp (analyze κ y))
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans ((resolution_sq y).trans hn)⟩

#print axioms exists_raised
#print axioms mode_moment

end ADM.Quantum.AntiWick.Infinite.Occupation
