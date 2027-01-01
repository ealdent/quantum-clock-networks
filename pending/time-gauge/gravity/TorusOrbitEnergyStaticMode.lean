import TorusOrbitEnergyStaticCauchy

/-! # Anisotropic Hessian estimates on the normalized Fourier tests -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

open TorusAtlas (tone_apply)

theorem wave_amplitude (i : Site) (k : Fin 2) :
    coefficient (wave i k).2 (idx i k) = 1 := by
  simp [coefficient,wave,tone_apply,(envelope_pos _).ne']

theorem wave_vanish {k : Fin 2} {j : Index} (hj : j ≠ idx i k) :
    coefficient (wave i k).2 j = 0 := by
  simp [coefficient,wave,tone_apply,hj]

theorem modalMass_basis (b : Band) (k : Fin 2) : modalMass (basisBand b k) ≤ 1 := by
  rw [modalMass,physicalMass_apply]
  cases b with
  | inl g =>
    by_cases h : k = 0
    · simp [basisBand,h,shearUnit,coefficient,Pi.single_apply]
    simp [basisBand,h,coefficient]
  | inr i =>
    rw [basisBand,tsum_eq_single (idx i k)]
    · rw [wave_amplitude]
      simp [wave]
    intro j hj
    rw [wave_vanish hj]
    norm_num

theorem modalCurve_basis (b : Band) (k : Fin 2) : modalCurve (basisBand b k) ≤ bandFreq b ^ 4 := by
  rw [modalCurve]
  cases b with
  | inl g =>
    by_cases h : k = 0 <;> simp [basisBand,h,shearUnit,coefficient,bandFreq]
  | inr i =>
    rw [basisBand,tsum_eq_single (idx i k)]
    · rw [wave_amplitude,bandFreq,siteFreq_eq i k]
      ring_nf
      exact le_rfl
    intro j hj
    rw [wave_vanish hj]
    norm_num

theorem static_tests (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (b : Band) (k : Fin 2) :
    |staticA u e d (0,basisBand b k,0)| ≤ 2*L*bandFreq b^2*Real.sqrt (Estatic u e d) ∧
    |staticA u e d (0,0,basisBand b k)| ≤ 2*L*bandFreq b^2*Real.sqrt (Estatic u e d) := by
  have hr := (domain_iff.mp hd).1
  have hl := h.pos
  have hm := modalMass_basis b k
  have hc := modalCurve_basis b k
  have hk : 1 ≤ bandFreq b ^ 4 := one_le_pow₀ (bandFreq_one b)
  have hb : L * (1 + bandFreq b ^ 4) ≤ (2*L*bandFreq b^2)^2 := by
    calc
      _ ≤ L * (4*L * bandFreq b ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        nlinarith only [mul_le_mul_of_nonneg_right h.one (zero_le_one.trans hk),hk]
      _ = _ := by ring
  constructor
  · exact static_cs_sqrt M h hd _ _ (by positivity) ((h.position _ hr _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hm hc) hl.le).trans hb))
  exact static_cs_sqrt M h hd _ _ (by positivity) ((h.momentum _ hr _).trans
    ((mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right (zero_le_one.trans hk))) hl.le).trans hb))

theorem static_mag (M : Margin u a e) (h : StaticBounds u a e L)
    (hd : d ∈ domain s a) (b : Band) :
    magBand (staticA u e d) b ≤ 8*L*bandFreq b^2*Real.sqrt (Estatic u e d) := by
  obtain ⟨h₁,h₂⟩ := static_tests M h hd b 0
  obtain ⟨h₃,h₄⟩ := static_tests M h hd b 1
  unfold magBand posBand momBand
  linarith only [h₁,h₂,h₃,h₄]

#print axioms modalMass_basis
#print axioms modalCurve_basis
#print axioms static_tests
#print axioms static_mag
end ADM.Quantum.Osgood
