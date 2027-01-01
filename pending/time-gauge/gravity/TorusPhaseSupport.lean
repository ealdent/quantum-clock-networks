import TorusPhaseCell

/-! # Every finite input of the common analytic chart lies in the coherent box -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

open TorusAtlas (includeFinite Ball)
open LatticeAtlas (toSequence toSequence_lt)

theorem supported {S : Finset Site} {s t r : ℝ} {z : Mode S → ℂ}
    (h : Ball s t (includeFinite S (decode b ρ S (r,z)))) : z ∈ box b ρ S t := by
  have x := (toSequence_lt h.radius (b.q (wavePhase S (r,z)).2)).mp h.old.x
  have p := (toSequence_lt h.radius (b.p (wavePhase S (r,z)).2)).mp h.old.p
  have hd := b.positive
  intro a _
  rcases a with i | ⟨i,k⟩
  · rw [mem_cell hd (weight_pos b ρ _)]
    exact ⟨(h.x i).le.trans (by rw [show size (S:=S) (.inl i) = 1 from rfl,mul_one]),
      (h.p i).le.trans (by rw [show size (S:=S) (.inl i) = 1 from rfl,mul_one])⟩
  cases k
  · let l := z (.inr (i,true)) - z (.inr (i,false))
    change coef • l ∈ cell b.unit (b.width i.val)⁻¹ (t * envelope (LatticeCharge.idx i.val 1))
    rw [cell_sum hd (inv_pos.mpr (b.pos _)), div_inv_eq_mul,← div_eq_mul_inv]
    have hp : |b.unit*b.width i.val * -l.re| < _ := p i 1
    rw [mul_neg,abs_neg] at hp
    exact ⟨hp.le,(x i 1).le⟩
  · change coef • (z (.inr (i,true))+z (.inr (i,false))) ∈
      cell b.unit (b.width i.val) (t * envelope (LatticeCharge.idx i.val 0))
    rw [cell_sum hd (b.pos _)]
    exact ⟨(x i 0).le,(p i 0).le⟩

#print axioms supported

end ADM.Quantum.TorusPhase
