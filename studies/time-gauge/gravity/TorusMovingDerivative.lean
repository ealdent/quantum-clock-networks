import TorusMovingWindow

/-! # Directional estimate for any motion of the comparison point -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

open Strong (strength_nn)

theorem Fixed.differentiate {r : ℝ} {v : ℝ → Input}
    (h : Fixed u d z C) (hc : 0 < C) (hv : 0 ≤ V) (hr : d.1 = z.1)
    (h₀ : v 0 = 0) (ht : ContinuousAt v 0)
    (hd : ∀ᶠ x in 𝓝 (0:ℝ), ‖v x‖ ≤ V * |x|)
    (hf : HasDerivAt (fun x => energy u (d + v x) (z + v x)) r 0) :
    |r| ≤ C * (2*V) * strength d z * sqrt (energy u d z) := by
  let Y := strength d z
  let y := sqrt (energy u d z)
  have hY : 0 ≤ Y := strength_nn _ _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have he : Tendsto (fun x => (d + v x,z + v x)) (𝓝 (0:ℝ)) (𝓝 (d,z)) := by
    have hw : Tendsto v (𝓝 0) (𝓝 0) := h₀ ▸ ht.tendsto
    simpa using (tendsto_const_nhds (x:=d) |>.add hw).prodMk_nhds
      (tendsto_const_nhds (x:=z) |>.add hw)
  let G := fun x : ℝ => C * (2*V) * Y * (y + (2*V*x) * Y)
  have hl : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (C * (2*V) * Y * y)) := by
    have hg : Continuous G := by unfold G; fun_prop
    simpa only [G,mul_zero,zero_mul,add_zero] using
      (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right.abs hl ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hd,
    mem_nhdsWithin_of_mem_nhds (he.eventually h)] with x hx hvx hs
  have hp : 0 < x := hx
  have hδ : travel d z (d + v x) (z + v x) ≤ 2*V*x := by
    rw [travel,add_sub_cancel_left,add_sub_cancel_left]
    rw [abs_of_pos hp] at hvx
    linarith only [hvx]
  have hc' := hs (by simp only [Prod.fst_add,hr])
    (by abel)
  simp only [zero_add,h₀,add_zero,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
  rw [inv_mul_le_iff₀ hp]
  refine hc'.trans ?_
  unfold G
  have hδ₀ := travel_nn d z (d+v x) (z+v x)
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hc.le) hY)
    (add_le_add (le_refl y) (mul_le_mul_of_nonneg_right hδ hY))
    (add_nonneg hy (mul_nonneg hδ₀ hY)) (by positivity)).trans_eq (by ring)

#print axioms Fixed.differentiate

end ADM.Quantum.Motion.Moving
