import SplitVolumeTensor

/-! # The transported ADM metric has the prescribed volume density -/

noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace ADM.Quantum
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Volume

def ofConfig (z : Q) : Volume := ⟨(g z).v, g_positive z⟩

theorem ofConfig_val (z : Q) : (ofConfig z).val = (g z).v := rfl

theorem ofConfig_sq (z : Q) : (ofConfig z).val ^ 2 = det (g z).q := by
  rw [sq]
  exact g_square z

theorem eq_of_val_sq {ρ η : Volume} (h : ρ.val ^ 2 = η.val ^ 2) : ρ = η := by
  apply Volume.ext
  apply eval_ext
  intro x
  rw [← Real.sqrt_sq (ρ.pos x).le,← Real.sqrt_sq (η.pos x).le,← map_pow,← map_pow,h]

theorem ofConfig_flat (f : R) : ofConfig (Quantum.flat f) = Volume.flat := by
  apply eq_of_val_sq
  simp [ofConfig_sq,flat_val,det,delta]

end Volume

namespace Stretch

variable {a : ℝ} (ha : |a| < 1)

/-- Spatial metric and scalar field pulled back by the same smooth map. -/
def pullConfig (z : Q) : Q :=
  config (pullTensor ha (g z).q) (σ ha (Quantum.phi z))
    (pullTensor_admissible ha (admissible z))

theorem pullConfig_q (z : Q) : (g (pullConfig ha z)).q = pullTensor ha (g z).q := rfl

theorem pullConfig_phi (z : Q) : Quantum.phi (pullConfig ha z) = σ ha (Quantum.phi z) := rfl

theorem pullConfig_volume (z : Q) :
    Volume.ofConfig (pullConfig ha z) = pullVolume ha (Volume.ofConfig z) := by
  apply Volume.eq_of_val_sq
  rw [Volume.ofConfig_sq,pullConfig_q,pullTensor_det,pullVolume_val,mul_pow,
    ← map_pow,Volume.ofConfig_sq]

theorem pullConfig_weight (z : Q) :
    (Volume.ofConfig (pullConfig ha z)).weight =
      (Volume.mk (J a) (J_pos ha)).weight * σ ha (Volume.ofConfig z).weight := by
  rw [pullConfig_volume,pullVolume_weight]

/-- Integrating an ordinary scalar against the transported metric volume is invariant. -/
theorem pullConfig_integral (z : Q) (f : R) :
    avg ((g (pullConfig ha z)).v * σ ha f) = avg ((g z).v * f) := by
  rw [← Volume.ofConfig_val,pullConfig_volume,pullVolume_val,Volume.ofConfig_val,
    mul_assoc,← map_mul,avg_change]

theorem pullConfig_flat (f : R) : (g (pullConfig ha (Quantum.flat f))).v = J a := by
  rw [← Volume.ofConfig_val,pullConfig_volume,Volume.ofConfig_flat,pullVolume_flat]

end Stretch

#print axioms Volume.ofConfig
#print axioms Volume.ofConfig_val
#print axioms Volume.ofConfig_sq
#print axioms Volume.eq_of_val_sq
#print axioms Volume.ofConfig_flat
#print axioms Stretch.pullConfig
#print axioms Stretch.pullConfig_q
#print axioms Stretch.pullConfig_phi
#print axioms Stretch.pullConfig_volume
#print axioms Stretch.pullConfig_weight
#print axioms Stretch.pullConfig_integral
#print axioms Stretch.pullConfig_flat

end ADM.Split.Finite.GNS
