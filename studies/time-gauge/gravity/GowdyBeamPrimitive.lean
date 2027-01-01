import GowdyBeamClassical

/-! # Parseval energy of a toroidal pair and the exact mixed derivative -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (Pair low high K)
variable {k l t a b : ℝ}

def primitive (f : Pair k) (t x : ℝ) :=
  x*(f.level t/t) - f.p (t,x)*f.v (t,x)/(4*t*k^2) + t*(f.q (t,x)*f.u (t,x))/4

theorem primitive_dx (hk : 0 < k) (ht : 0 < t) (f : Pair k) (x : ℝ) :
    HasDerivAt (primitive f t) (energy f.q (t,x)) x := by
  have hv : f.v (t,x)^2 = k^2 * (f.c.p t^2 + f.s.p t^2 - f.p (t,x)^2) := by
    simp only [Pair.v,Pair.p,Mode.momentGradient,Mode.moment]
    linear_combination k^2 * (f.c.p t^2 + f.s.p t^2) * Real.sin_sq_add_cos_sq (k*x)
  have hu : f.u (t,x)^2 = k^2 * (f.c.q t^2 + f.s.q t^2 - f.q (t,x)^2) :=
    f.c.gradient_sq f.s t x
  convert (((hasDerivAt_id' x).mul_const (f.level t/t)).sub
      (((f.px t x).mul (f.vx t x)).div_const (4*t*k^2))).add
    ((((f.qx t x).mul (f.ux t x)).const_mul t).div_const 4) using 1
  rw [energy,f.dt_q ht x,f.dx_q,← sq (f.v (t,x)),← sq (f.u (t,x)),hv,hu,Pair.level]
  dsimp only
  field_simp
  ring

/-- The cross-energy of distinct harmonics is an exact derivative on the circle. -/
def mixed (f : Pair l) (g : Pair k) (t x : ℝ) :=
  (f.v (t,x)*g.p (t,x) - f.p (t,x)*g.v (t,x)) / (t*(k^2-l^2)) +
    t*((-l^2*f.q (t,x))*g.u (t,x) - f.u (t,x)*(-k^2*g.q (t,x))) / (k^2-l^2)

theorem mixed_dx (hk : k^2 ≠ l^2) (ht : 0 < t) (f : Pair l) (g : Pair k) (x : ℝ) :
    HasDerivAt (mixed f g t)
      (f.p (t,x)*g.p (t,x)/t + t*f.u (t,x)*g.u (t,x)) x := by
  have h1 := ((f.vx t x).mul (g.px t x)).sub ((f.px t x).mul (g.vx t x))
  have h2 := (((f.qx t x).const_mul (-l^2)).mul (g.ux t x)).sub
    ((f.ux t x).mul ((g.qx t x).const_mul (-k^2)))
  convert (h1.div_const (t*(k^2-l^2))).add ((h2.const_mul t).div_const (k^2-l^2)) using 1
  have hh := sub_ne_zero.mpr hk
  field_simp
  ring

theorem combined_dx (hk : 0 < k) (hl : 0 < l) (hg : k^2 ≠ l^2)
    (ht : 0 < t) (f : Pair l) (g : Pair k) (x : ℝ) :
    HasDerivAt (fun x => primitive f t x + primitive g t x + mixed f g t x)
      (energy (f.q+g.q) (t,x)) x := by
  convert ((primitive_dx hl ht f x).add (primitive_dx hk ht g x)).add
    (mixed_dx hg ht f g x) using 1
  simp only [energy,Pair.dt_sum f g (t,x) ht,Pair.dx_sum f g (t,x) ht,Pi.add_apply,
    f.dt_q ht x,g.dt_q ht x,f.dx_q,g.dx_q]
  field_simp
  ring

#print axioms primitive_dx
#print axioms combined_dx


theorem two_energy (A : ℝ) (n : ℕ) (ht : 0 < t) :
    total (energy (Defect.phi A n)) t 0 =
      circumference * ((low A).level t/t + (high A n).level t/t) := by
  have he := Defect.energy_cont (Defect.smooth_phi A n).regular ht
  unfold total Defect.phi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => combined_dx (Defect.K_pos n) zero_lt_one (Defect.K_gap n)
      ht (low A) (high A n) x) (he.intervalIntegrable _ _)]
  obtain ⟨hlq,hlp,hlu,hlv⟩ := Defect.low_period A t 0
  obtain ⟨hhq,hhp,hhu,hhv⟩ := Defect.high_period A n t 0
  simp only [primitive,mixed,hlq,hlp,hlu,hlv,hhq,hhp,hhu,hhv,circumference]
  ring

theorem one_energy (A : ℝ) (ht : 0 < t) :
    total (energy (low A).q) t 0 = circumference * ((low A).level t/t) := by
  have he := Defect.energy_cont (low A).regular ht
  unfold total
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_dx zero_lt_one ht (low A) x) (he.intervalIntegrable _ _)]
  obtain ⟨hlq,hlp,hlu,hlv⟩ := Defect.low_period A t 0
  simp only [primitive,hlq,hlp,hlu,hlv,circumference]
  ring

#print axioms two_energy
#print axioms one_energy

end ADM.Gowdy.Beam
