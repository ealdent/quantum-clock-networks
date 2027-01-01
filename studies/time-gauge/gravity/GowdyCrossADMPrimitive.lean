import GowdyCrossADMConverse

/-! # Constructing the remaining metric coefficient

From two nonlinear waves alone the current is closed. Integrating on
rectangles gives a primitive with prescribed value at one base point.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def primitive (φ ψ : Field) (c s : ℝ) (p : ℝ × ℝ) :=
  c + (∫ u in s..p.1, density φ ψ (u,p.2)) + ∫ y in 0..p.2, current φ ψ (s,y)

structure Primitive (φ ψ γ : Field) : Prop where
  t : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun u => γ (u,p.2)) (density φ ψ p) p.1
  x : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun y => γ (p.1,y)) (current φ ψ p) p.2

variable {φ ψ γ : Field} {s t : ℝ}

theorem weight_smooth (hφ : Smooth2 φ) : Smooth1 (weight φ) := by
  intro p hp
  exact ((contDiffAt_const.mul ((hφ.at_point p hp).of_le (m := 1)
    (by norm_num))).exp).div (contDiffAt_fst.pow 2) (sq_pos_of_pos hp).ne'

theorem density_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (density φ ψ) :=
  fun p hp => (hφ.energy_smooth p hp).add ((weight_smooth hφ p hp).mul (hψ.energy_smooth p hp))

theorem current_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (current φ ψ) :=
  fun p hp => (hφ.flux_smooth p hp).add ((weight_smooth hφ p hp).mul (hψ.flux_smooth p hp))

theorem Waves.balance (hw : Waves φ ψ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    (∫ x in a..b, current φ ψ (t,x)) - (∫ x in a..b, current φ ψ (s,x)) =
      ∫ u in s..t, density φ ψ (u,b) - density φ ψ (u,a) := by
  have hc := (density_smooth hφ hψ).dx_cont
  have hj := current_smooth hφ hψ
  rw [← intervalIntegral.integral_sub ((space_cont hj.cont ht).intervalIntegrable _ _)
    ((space_cont hj.cont hs).intervalIntegrable _ _)]
  calc
    _ = ∫ x in a..b, ∫ u in s..t, dx (density φ ψ) (u,x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => current φ ψ (u,x))
        (fun u hu => ?_) (time_integrable hc hs ht x)
      have hp := time_pos hs ht hu
      rw [← hw.closed hφ.regular hψ.regular (u,x) hp]
      exact hj.t (u,x) hp
    _ = ∫ u in s..t, ∫ x in a..b, dx (density φ ψ) (u,x) := halfPlane_swap hc hs ht a b
    _ = _ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hp := time_pos hs ht hu
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => density φ ψ (u,x))
        (fun x _ => density_x hφ.regular hψ.regular (u,x) hp)
        ((space_cont hc hp).intervalIntegrable _ _)

theorem primitive_base (φ ψ : Field) (c s : ℝ) : primitive φ ψ c s (s,0) = c := by
  simp [primitive]

theorem Waves.alternate (hw : Waves φ ψ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hs : 0 < s) (ht : 0 < t) (c x : ℝ) : primitive φ ψ c s (t,x) =
      c + (∫ u in s..t, density φ ψ (u,0)) + ∫ y in 0..x, current φ ψ (t,y) := by
  have h := hw.balance hφ hψ hs ht 0 x
  have hc := (density_smooth hφ hψ).cont
  rw [intervalIntegral.integral_sub (time_integrable hc hs ht x)
    (time_integrable hc hs ht 0)] at h
  simp only [primitive]
  linarith

theorem Waves.primitive (hw : Waves φ ψ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hs : 0 < s) (c : ℝ) : Primitive φ ψ (Canonical.primitive φ ψ c s) where
  t p hp := by
    have hc := (density_smooth hφ hψ).cont
    have h := time_cont hc p.2
    exact ((intervalIntegral.integral_hasDerivAt_right (time_integrable hc hs hp p.2)
      (h.stronglyMeasurableAtFilter isOpen_Ioi p.1 hp)
      (h.continuousAt (lt_mem_nhds hp))).const_add c).add_const
        (∫ y in 0..p.2, current φ ψ (s,y))
  x p hp := by
    simp_rw [hw.alternate hφ hψ hs hp]
    exact ((space_cont (current_smooth hφ hψ).cont hp).integral_hasStrictDerivAt 0
      p.2).hasDerivAt.const_add _

theorem Primitive.equations (h : Primitive φ ψ γ) (hw : Waves φ ψ) :
    Equations φ ψ γ :=
  fun p hp => ⟨(hw p hp).1,(hw p hp).2,(h.t p hp).deriv,(h.x p hp).deriv⟩

theorem of_equations (he : Equations φ ψ γ) (hγ : Regular γ) :
    Primitive φ ψ γ where
  t p hp := by rw [← (he p hp).2.2.1]; exact hγ.t p hp
  x p hp := by rw [← (he p hp).2.2.2]; exact hγ.x p hp

theorem Primitive.time_difference (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ u in s..t, density φ ψ (u,x)) = γ (t,x) - γ (s,x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => γ (u,x))
    (fun u hu => h.t (u,x) (time_pos hs ht hu))
    (time_integrable (density_smooth hφ hψ).cont hs ht x)

theorem Primitive.space_difference (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (ht : 0 < t) (a b : ℝ) : (∫ x in a..b, current φ ψ (t,x)) = γ (t,b) - γ (t,a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => γ (t,x))
    (fun x _ => h.x (t,x) ht)
    ((space_cont (current_smooth hφ hψ).cont ht).intervalIntegrable _ _)

theorem Primitive.unique (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hs : 0 < s) (p : ℝ × ℝ) (hp : 0 < p.1) :
    γ p = primitive φ ψ (γ (s,0)) s p := by
  rw [primitive,h.time_difference hφ hψ hs hp,h.space_difference hφ hψ hs]
  simp only [Prod.mk.eta]
  ring

#print axioms primitive
#print axioms Primitive
#print axioms weight_smooth
#print axioms density_smooth
#print axioms current_smooth
#print axioms Waves.balance
#print axioms primitive_base
#print axioms Waves.alternate
#print axioms Waves.primitive
#print axioms Primitive.equations
#print axioms of_equations
#print axioms Primitive.time_difference
#print axioms Primitive.space_difference
#print axioms Primitive.unique
end ADM.Gowdy.Cross.Canonical
