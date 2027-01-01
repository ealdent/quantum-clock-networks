import GowdyCrossRecoverBase

/-! # Integrating a compatible pair of slopes

A continuous spatial derivative at launch agrees with the prescribed slope.
The equality of mixed partials propagates this compatibility at all positive
times by integration over the rectangle with opposite corners (s,0), (t,x).
Both orders of the two time endpoints are allowed. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def integrate (s : ℝ) (g : ℝ → ℝ) (F : Field) : Field := fun p =>
  g p.2 + ∫ t in s..p.1, F (t,p.2)

structure Gradient (z F G : Field) : Prop where
  time : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun t => z (t,p.2)) (F p) p.1
  space : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun x => z (p.1,x)) (G p) p.2

variable {z F G : Field} {g : ℝ → ℝ}

theorem integrated_trace (s : ℝ) (g : ℝ → ℝ) (F : Field) (x : ℝ) :
    integrate s g F (s,x) = g x := by simp [integrate]

theorem integrated_periodic (hs : 0 < s) (hg : Function.Periodic g (2*π))
    (hf : Periodic F) : Periodic (integrate s g F) := by
  intro t ht x
  rw [integrate,integrate,hg x]
  apply congrArg (g x + ·)
  exact intervalIntegral.integral_congr fun u hu => hf u (time_pos hs ht hu) x

private theorem rectangle (hs : 0 < s) (ht : 0 < t) (hf : Smooth1 F) (hh : Smooth1 G)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → dt G p = dx F p) (x : ℝ) :
    (∫ y in 0..x, G (t,y)) - (∫ y in 0..x, G (s,y)) =
      ∫ u in s..t, F (u,x) - F (u,0) := by
  rw [← intervalIntegral.integral_sub ((space_cont hh.cont ht).intervalIntegrable _ _)
    ((space_cont hh.cont hs).intervalIntegrable _ _)]
  calc
    _ = ∫ y in 0..x, ∫ u in s..t, dx F (u,y) := by
      apply intervalIntegral.integral_congr
      intro y _
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => G (u,y))
        (fun u hu => ?_) (time_integrable hf.dx_cont hs ht y)
      have hu' := time_pos hs ht hu
      rw [← h (u,y) hu']
      exact hh.t (u,y) hu'
    _ = ∫ u in s..t, ∫ y in 0..x, dx F (u,y) := halfPlane_swap hf.dx_cont hs ht 0 x
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' := time_pos hs ht hu
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => F (u,y))
        (fun y _ => hf.x (u,y) hu') ((space_cont hf.dx_cont hu').intervalIntegrable _ _)

private theorem integrated_path (hs : 0 < s) (ht : 0 < t) (hf : Smooth1 F) (hh : Smooth1 G)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → dt G p = dx F p)
    (hg : ∀ x, HasDerivAt g (G (s,x)) x) (x : ℝ) :
    integrate s g F (t,x) = integrate s g F (t,0) + ∫ y in 0..x, G (t,y) := by
  have h₀ : (∫ y in 0..x, G (s,y)) = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
      ((space_cont hh.cont hs).intervalIntegrable _ _)
  have he := rectangle hs ht hf hh h x
  rw [h₀,intervalIntegral.integral_sub (time_integrable hf.cont hs ht x)
    (time_integrable hf.cont hs ht 0)] at he
  simp only [integrate]
  linarith

theorem integrated_gradient (hs : 0 < s) (hf : Smooth1 F) (hh : Smooth1 G)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → dt G p = dx F p)
    (hg : ∀ x, HasDerivAt g (G (s,x)) x) : Gradient (integrate s g F) F G where
  time p hp := by
    have hc := time_cont hf.cont p.2
    exact (intervalIntegral.integral_hasDerivAt_right
      (time_integrable hf.cont hs hp p.2)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi p.1 hp)
      (hc.continuousAt (lt_mem_nhds hp))).const_add (g p.2)
  space p hp := by
    have he : (fun x => integrate s g F (p.1,x)) =
        fun x => integrate s g F (p.1,0) + ∫ y in 0..x, G (p.1,y) :=
      funext (integrated_path hs hp hf hh h hg)
    rw [he]
    exact ((space_cont hh.cont hp).integral_hasStrictDerivAt 0 p.2).hasDerivAt.const_add _

theorem Gradient.time_difference (h : Gradient z F G) (hf : Smooth1 F)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ u in s..t, F (u,x)) = z (t,x) - z (s,x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => z (u,x))
    (fun u hu => h.time (u,x) (time_pos hs ht hu)) (time_integrable hf.cont hs ht x)

theorem Gradient.space_difference (h : Gradient z F G) (hg : Smooth1 G)
    (ht : 0 < t) (a b : ℝ) :
    (∫ x in a..b, G (t,x)) = z (t,b) - z (t,a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => z (t,x))
    (fun x _ => h.space (t,x) ht) ((space_cont hg.cont ht).intervalIntegrable _ _)

#print axioms integrate
#print axioms Gradient
#print axioms Gradient.time
#print axioms Gradient.space
#print axioms integrated_trace
#print axioms integrated_periodic
#print axioms integrated_gradient
#print axioms Gradient.time_difference
#print axioms Gradient.space_difference

end ADM.Gowdy.Cross.Char
