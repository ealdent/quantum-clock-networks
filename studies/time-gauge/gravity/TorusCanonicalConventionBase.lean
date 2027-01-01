import SliceWeylFockTower

/-! # One-particle convention for sine-first standing coordinates -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Convention
open scoped Real Topology ComplexConjugate InnerProductSpace Classical
open ADM.Quantum.TensorForm (Forward forward_iff forward_ne)
open ADM.Quantum.AntiWick (basis)
open ADM.Slice.WaveSharp (Momentum phase phase_add phase_norm phase_neg)
open ADM.Slice.WaveSharp.Particles (rot rot_apply rot_add rot_zero turn)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

/-- Creation coefficients on positive and negative traveling slots. -/
def factor (b : Bool) : ℂ := if b then Complex.I else -Complex.I

def quarter (k : Mode) : ℝ := if Forward k.1 then π/2 else -(π/2)

/-- Fixed rephasing from geometric modes to chart creation coefficients. -/
def packet (a : Mode → ℂ) (k : Mode) : ℂ := phase (quarter k) * a k

theorem factor_label (i : WaveMode) :
    phase (quarter (waveLabel i)) = factor i.2 := by
  have he : phase (π/2) = Complex.I := by
    rw [phase,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
  rcases i with ⟨⟨p,j⟩,b⟩
  have hp := p.property
  have hn := (forward_iff (forward_ne hp)).mp hp
  cases b <;> simp [quarter,waveLabel,hp,hn,factor,phase_neg,he]

theorem packet_label (a : Mode → ℂ) (i : WaveMode) :
    packet a (waveLabel i) = factor i.2 * a (waveLabel i) := by
  rw [packet,factor_label]

theorem packet_norm (a : Mode → ℂ) (k : Mode) : ‖packet a k‖ = ‖a k‖ := by
  rw [packet,norm_mul,phase_norm,one_mul]

theorem packet_sum {a : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2)) :
    Summable (fun k => ‖packet a k‖^2) := by
  simpa only [packet_norm] using ha

theorem packet_zero {a : Mode → ℂ} (h0 : ∀ j, a (0,j) = 0) :
    ∀ j, packet a (0,j) = 0 := by
  intro j
  rw [packet,h0,mul_zero]

#print axioms factor_label
#print axioms packet_label
#print axioms packet_sum

end ADM.Slice.Tidal.Fock.Convention
