import TorusOrbitEnergyRemainder

/-! # The de Sitter center and its quantum labels -/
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
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

theorem vacuum_nine (w : Window u a) (ht : T ≤ a) :
    ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w vacuumEnergy := by
  obtain ⟨B,hB,h⟩ := actual_remainder w
  exact h.nine w hB ht

theorem center_vacuum (u : Atlas s c) :
    LatticeExact.Vacuum c (u.z (s,0,0)) (u.W (s,0,0)) :=
  u.diagonal (x:=0) (a:=0) (b:=0) u.near.self_of_nhds

theorem center_labels (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    labels β ρ (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext t j
  rw [labels,Packet.Chart.canonical_eq]
  rcases j with g|⟨i,(_|_)⟩ <;> apply Complex.ext <;>
    simp [TorusAtlas.Clip.encode,TorusAtlas.Clip.qr,TorusAtlas.Clip.pi]

theorem orbit_center (f : Labels → ℝ) : Packet.orbit f 0 = f 0 := by
  have circ (j : I) (g : Labels → ℝ) : Packet.circle j g 0 = g 0 := by
    have h0 (t : ℝ) : AntiWick.turn (AntiWick.Infinite.component j) t 0 = 0 := by
      funext i
      simp [AntiWick.turn]
    simp only [Packet.circle,h0,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  rw [Packet.orbit,circ,circ,circ]

theorem vacuum_barrier (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) :
    ∃ D > 0, ∃ C ≥ 0, ∃ F, OrbitMinimum T (costAt β ρ w vacuumEnergy) F ∧
      Barrier T D C β ρ w F ∧ Track T F (fun _ => 0) := by
  obtain ⟨D,hD,C,hC,h9⟩ := vacuum_nine w ht'
  obtain ⟨F,hF,hB,v⟩ := (vacuum_path w ht ht').barrier
    (vacuum_regular s w.pos) hD hC h9 β ρ
  have q := v.barrier_track hB
  rw [center_labels] at q
  exact ⟨D,hD,C,hC,F,hF,hB,q⟩

#print axioms vacuum_nine
#print axioms center_vacuum
#print axioms center_labels
#print axioms orbit_center
#print axioms vacuum_barrier
end ADM.Quantum.Osgood
