import AntisymTransport

/-! # Calibration removes the gravitational contribution to the response exactly -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem first_polarization (r s f a : R) :
    leading r s f a - leading r s 1 (a*f) = metricProbe r s f a := by
  simp only [leading,metricProbe,lie_split r s f,lapse_times]
  ring

theorem calibrated_leading (r s f a : R) :
    3 * leading r s f a - 7 * leading r s 1 (a*f) +
    2 * (leading (r*f) s 1 a + leading r (s*f) 1 a) = 5 * metricProbe r s f a := by
  simp only [leading,metricProbe,lie_split r s f,lapse_times]
  rw [← mul_add (Half.lapse a) (lie (xi (r*f) s) 1),lie_pair]
  ring

private theorem balance {A : Type} [CommRing A]
    (h b f t x l l₁ l₂ q q₁ q₂ : A) (hh : 2*h = 1)
    (hl : l₁+l₂ = 2*f*l+x) (hq : q₁+q₂ = 2*f*q) :
    3 * (((3*h-5)*b*(x+f*l) - 5*h*f*q)*t) -
    7 * (((3*h-5)*(f*b)*l - 5*h*1*(f*q+b*x))*t) +
    2 * ((((3*h-5)*b*l₁ - 5*h*1*q₁)*t) + (((3*h-5)*b*l₂ - 5*h*1*q₂)*t)) = 0 := by
  linear_combination 2*(3*h-5)*b*t*hl - 10*h*t*hq + 25*b*x*t*hh

theorem calibrated_correction (r s f a : R) :
    3 * correction r s f a - 7 * correction r s 1 (a*f) +
    2 * (correction (r*f) s 1 a + correction r (s*f) 1 a) = 0 := by
  simp only [correction_formula,lie_split r s f,c_one,chi_times,
    Electric.Chart.dir_mul]
  exact balance _ _ _ _ _ _ _ _ _ _ _ two_half (lie_pair r s f) (dir_pair r s f (chi a))

#print axioms first_polarization
#print axioms calibrated_leading
#print axioms calibrated_correction
end ADM.Quantum.Response.Antisym
