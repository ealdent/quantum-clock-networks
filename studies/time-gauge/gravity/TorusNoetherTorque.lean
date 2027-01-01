import TorusNoetherLimit

/-! # The Noether identity on the infinite-dimensional graph of the rates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Noether
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site Data idx angular)
open LatticeAtlas (Sequence coefficient site envelope loss lighter envelope_pos)
open TensorForm (Index)
open TorusMetric
variable {s c : ℝ} {u : Atlas s c} {d v : State} {S : Finset Site}
  {γ : ℝ → State} {τ : ℝ}

open LatticeChart (rotationVelocity translationVelocity unitCoord)
open TorusModuli (embed waves)
open LatticeAtlas (truncated)
open Homogeneous (Rate)

private theorem rate_x (hr : Rate u d v) (i : Site) (b : Fin 2) :
    coefficient v.2.1.2 (idx i b) = (-4/c) * fderiv ℝ u.H d (0,0,wave i b) := by
  rw [← frame_read,LatticeAtlas.atom_pack (idx i b) |>.symm,LatticeLift.field_pair]
  exact hr.position.2 _

private theorem rate_p (hr : Rate u d v) (i : Site) (b : Fin 2) :
    coefficient v.2.2.2 (idx i b) = -(-4/c) * fderiv ℝ u.H d (0,wave i b,0) := by
  rw [← frame_read,LatticeAtlas.atom_pack (idx i b) |>.symm,LatticeLift.field_pair]
  exact hr.momentum.2 _

theorem turn_pair (D : State →L[ℝ] ℝ) (S : Finset Site) (j : I) (d : State) :
    D (turn S j d) =
      ∑ i : ↥S, ∑ b : Fin 2,
        (rotationVelocity j (truncated S d.2.1.2) i b * D (0,wave i.val b,0)
        + rotationVelocity j (truncated S d.2.2.2) i b * D (0,0,wave i.val b)) := by
  let L := D.comp ((includeFinite S).comp embed)
  have h := LatticeChart.vertical_fderiv L 0
    (rotationVelocity j (truncated S d.2.1.2)) (rotationVelocity j (truncated S d.2.2.2))
  simp only [LatticeChart.xPartial,LatticeChart.pPartial,L.fderiv] at h
  have hx (i : ↥S) (b : Fin 2) : L (0,unitCoord i b,0) = D (0,wave i.val b,0) := by
    change D (0,liftCoord S (0,unitCoord i b),liftCoord S 0) = _
    rw [map_zero,lift_wave i.property]
  have hp (i : ↥S) (b : Fin 2) : L (0,0,unitCoord i b) = D (0,0,wave i.val b) := by
    change D (0,liftCoord S 0,liftCoord S (0,unitCoord i b)) = _
    rw [map_zero,lift_wave i.property]
  simp only [hx,hp] at h
  exact h

theorem torque_sum (hr : Rate u d v) (j : I) (S : Finset Site) :
    ∑ i ∈ S, (term j d.2.1 v.2.2 i + term j v.2.1 d.2.2 i) =
      -(-4/c) * fderiv ℝ u.H d (turn S j d) := by
  rw [← Finset.sum_coe_sort,turn_pair,mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_two,rotationVelocity,truncated,term,angular,rate_x hr,rate_p hr,
    if_true,one_ne_zero,if_false]
  ring

theorem noether (hd : Ball s u.t d) (hr : Rate u d v) (j : I) :
    moment j (d.2.1,v.2.2) + moment j (v.2.1,d.2.2) = 0 := by
  apply ((terms j d.2.1 v.2.2).add (terms j v.2.1 d.2.2)).unique
  change Tendsto (fun S => ∑ i ∈ S, (term j d.2.1 v.2.2 i + term j v.2.1 d.2.2 i))
    atTop (𝓝 0)
  simp only [torque_sum hr]
  simpa only [mul_zero] using (torque_limit hd j).const_mul (-(-4/c))

theorem charge_derivative (hd : Ball s u.t (γ τ)) (hγ : HasDerivAt γ v τ)
    (hr : Rate u (γ τ) v) (j : I) :
    HasDerivAt (fun r => u.charge (γ r) j) 0 τ := by
  rw [← noether hd hr j]
  exact derivative hd hγ j

#print axioms torque_sum
#print axioms noether
#print axioms charge_derivative

end ADM.Quantum.TorusAtlas.Noether
