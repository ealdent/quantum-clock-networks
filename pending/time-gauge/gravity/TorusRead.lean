import TorusReadRisk

/-! # A single calibrated detector for a converging family of clock paths -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

open MeasureTheory

/-- Fix a single calibration using the limiting Hamiltonian. Given a desired
time error η, every sufficiently accurate cutoff works on the same window.
The same decoder and the same phase work at every true time in that window. -/
theorem stable_readout {A : Path E} {κ s : ℝ} {p x : E} {v : ℝ}
    (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hd : HasDerivAt (read A κ s p x) v s)
    (hv' : v ≠ 0) (hk : κ ≠ 0) {α : Type} {l : Filter α} {a b : ℝ} (F : α → Path E)
    (hs : s ∈ Ioo a b)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc a b, ‖(F i).H t - A.H t‖ < ε) :
    ∃ r > 0, window s r ⊆ Ioo a b ∧
      ∃ h : Ramp (read A κ s p x) s r v,
      ∀ η > 0, ∀ᶠ i in l, Ramp (read (F i) κ s p x) s r v ∧
        ∀ t ∈ window s r, ∀ N : ℕ, 0 < N →
          (sample (read (F i) κ s p x t) N).real {ω | η < |t - h.decode (frequency ω)|} ≤
            4 / ((N:ℝ) * (v*η)^2) := by
  obtain ⟨r,hr,hsub,h,hF⟩ := persistent A κ p x F hs hu hd hv'
  refine ⟨r,hr,hsub,h,fun η hη => ?_⟩
  have hv : 0 < |v| := abs_pos.mpr hv'
  let ε := |v| * η / 4
  have he : 0 < ε := by unfold ε; positivity
  let δ := ε / (2 * |κ| * r)
  have hd : 0 < δ := by unfold δ; positivity

  have heq : 2 * (|κ| * δ * r) = ε := by
    rw [show 2 * (|κ| * δ * r) = (2 * |κ| * r) * δ from by ring]
    exact mul_div_cancel₀ _ (by positivity)
  have htau : (2 * (|κ| * δ * r) + ε) / (|v|/2) = η := by
    change (2 * (|κ| * δ * r) + ε) / (|v|/2) = η
    rw [heq,div_eq_iff (half_pos hv).ne']
    unfold ε
    ring
  filter_upwards [hF,hu δ hd] with i hi hi'
  refine ⟨hi,?_⟩
  intro t ht N hN
  have hc : ∀ u ∈ window s r, ‖A.H u - (F i).H u‖ ≤ δ := by
    intro u hmem
    rw [norm_sub_rev]
    exact (hi' u (Ioo_subset_Icc_self (hsub hmem))).le
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb₀ := bias A (F i) κ s t hp hx (δ:=δ)
    (fun u hu' => hc u (uIcc_subset_Icc h.center ht hu'))
  have hl : |t-s| ≤ r := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hb := h.shots ht (read_mem (F i) κ s t p x hp hx)
    (hb₀.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg _) hδ)) zero_le_two)) he hN
  rw [htau] at hb
  refine hb.trans_eq ?_
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  change 1 / (4 * (N:ℝ) * ε^2) = 4 / ((N:ℝ) * (v*η)^2)
  have hsquare : ε^2 = (v*η)^2/16 := by
    unfold ε
    rw [div_pow,mul_pow,sq_abs]
    ring
  rw [hsquare]
  field_simp
  ring

theorem Protocol.reliable {A : Path E} {κ s : ℝ} {p q : E} {z : ℂ}
    (P : Protocol A κ s p q z) {α : Type} {l : Filter α} {a b : ℝ} (F : α → Path E)
    (hs : s ∈ Ioo a b)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc a b, ‖(F i).H t - A.H t‖ < ε) :
    let v := κ * (z * ⟪p,A.H s q⟫_ℂ).im
    let x := balanced p q z
    ∃ r > 0, window s r ⊆ Ioo a b ∧
      ∃ h : Ramp (read A κ s p x) s r v,
      ∀ η > 0, ∀ᶠ i in l, Ramp (read (F i) κ s p x) s r v ∧
        ∀ t ∈ window s r, ∀ N : ℕ, 0 < N →
          (sample (read (F i) κ s p x t) N).real {ω | η < |t - h.decode (frequency ω)|} ≤
            4 / ((N:ℝ) * (v*η)^2) := by
  exact stable_readout P.target P.unit P.derivative P.nonzero
    (left_ne_zero_of_mul P.nonzero) F hs hu

#print axioms stable_readout

#print axioms Protocol.reliable
#print axioms Protocol.common
#print axioms clock
#print axioms dark

end ADM.Quantum.TorusRead
