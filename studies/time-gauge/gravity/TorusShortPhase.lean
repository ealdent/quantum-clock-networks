import TorusShortCenter

/-! # Uniform scalar approximation over bounded multiples of ℏ -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

def phasor (κ L v : ℝ) := Complex.exp (-Complex.I * (κ:ℂ) * (v:ℂ) * (L:ℂ))

theorem phasor_norm (κ L v : ℝ) : ‖phasor κ L v‖ = 1 := by
  simp [phasor,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem phasor_eq (κ L s v : ℝ) {h : ℝ} (hh : 0 < h) :
    Complex.exp (-Complex.I * ((κ/h : ℝ):ℂ) *
      (∫ _ in s..s+h*v, ((L:ℝ):ℂ))) = phasor κ L v := by
  rw [intervalIntegral.integral_const,add_sub_cancel_left,Complex.real_smul]
  simp only [phasor,Complex.ofReal_div,Complex.ofReal_mul]
  congr 1
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

def propagator (A : Family) (κ s h v : ℝ) := (A h).U (κ/h) s (s+h*v)

def PacketPhase (A : Family) (κ s L : ℝ) (ψ : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    ‖propagator A κ s h v (ψ h) - phasor κ L v • ψ h‖ ≤ ε

open AntiWick.Infinite.Ray (approximate_phase)
variable {A : Family} {α : Labels} {L : ℝ} {ψ : ℝ → ↥neutral}

theorem phase_error {h v μ : ℝ} (hh : 0 < h) (hv : 0 ≤ v) (κ : ℝ) (x : ↥neutral)
    (he : ∀ y ∈ Icc s (s+h*v), ‖(A h).H y x - (L:ℂ) • x‖ ≤ μ) :
    ‖propagator A κ s h v x - phasor κ L v • x‖ ≤ μ * (|κ| * v) := by
  have hv' := mul_nonneg hh.le hv
  have hle : s ≤ s + h*v := le_add_of_nonneg_right hv'
  have hp := approximate_phase (A h) (κ/h) hle (fun _ => L) continuousOn_const x he
  rw [phasor_eq κ L s v hh,norm_sub_rev,add_sub_cancel_left,Real.norm_eq_abs,
    abs_of_nonneg hv',abs_div,abs_of_pos hh] at hp
  exact hp.trans_eq (by field_simp)

theorem local_phase (ha : Stable A s) (hc : Center A s α L) (hψ : Localized α ψ)
    (κ : ℝ) : PacketPhase A κ s L ψ := by
  intro D hD ε he
  let μ := ε/(|κ| * D+1)
  have hm : 0 < μ := by unfold μ; positivity
  obtain ⟨δ,hd,hg⟩ := near ha hc hψ hm
  have ht : Tendsto (fun h : ℝ => h*D) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const D
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hd),hg] with h hh hd' hψ' v hv
  have hh' : 0 < h := hh
  have he' (y : ℝ) (hy : y ∈ Icc s (s+h*v)) :
      ‖(A h).H y (ψ h) - (L : ℂ) • ψ h‖ ≤ μ := by
    apply hψ'
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact (sub_le_iff_le_add'.mpr hy.2).trans_lt
      ((mul_le_mul_of_nonneg_left hv.2 hh'.le).trans_lt hd')
  refine (phase_error hh' hv.1 κ (ψ h) he').trans ?_
  calc
    _ ≤ μ * (|κ| * D+1) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one)) hm.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

#print axioms phasor_norm
#print axioms phasor_eq
#print axioms phase_error
#print axioms local_phase

end ADM.Quantum.TorusAtlas.Clip.Short
