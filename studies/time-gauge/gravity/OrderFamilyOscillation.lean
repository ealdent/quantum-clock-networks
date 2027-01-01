import OrderFamilyLifted

/-! # Separating the two frequencies from a single asymptotic wave -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

def halfPeriod (B : Theory) := Real.pi * rateH B.c / B.m

theorem turn (hm : 0 < B.m) (t : ℝ) : rotate B (t + halfPeriod B) = -rotate B t := by
  have b : (B.m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have c : (rateH B.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.speed
  have e : Complex.I * (B.m:ℂ) * ((t + halfPeriod B:ℝ):ℂ) / (rateH B.c:ℂ) =
      Complex.I * (B.m:ℂ) * (t:ℂ) / (rateH B.c:ℂ) + Real.pi * Complex.I := by
    unfold halfPeriod
    push_cast
    field_simp
  rw [rotate,e,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,rotate]

theorem remove_unit {r f : ℝ → ℂ} (e : ∀ t, ‖r t‖ = 1) :
    Tendsto (fun t => r t * f t) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,tendsto_zero_iff_norm_tendsto_zero (f := f)]
  simp only [norm_mul,e,one_mul]

theorem shifted {f : ℝ → ℂ} {v : ℂ} (h : Tendsto f atTop (𝓝 v)) (s : ℝ) :
    Tendsto (fun t => f (t+s)) atTop (𝓝 v) :=
  h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)

def evenPart (B : Theory) (w : ℝ → ℂ) (t : ℝ) :=
  (w t + w (t+halfPeriod B)) / 2

def oddPart (B : Theory) (w : ℝ → ℂ) (t : ℝ) :=
  rotate B t * (w t - w (t+halfPeriod B)) / 2

def Pattern (B : Theory) (w : ℝ → ℂ) (a b : ℂ) :=
  Tendsto (fun t => rotate B t * (w t - a)) atTop (𝓝 b)

variable {w : ℝ → ℂ} {a b : ℂ}

theorem Pattern.clean (h : Pattern B w a b) (hm : 0 < B.m) :
    Tendsto (fun t => rotate B t * (w (t+halfPeriod B)-a)) atTop (𝓝 (-b)) := by
  simpa only [turn hm,neg_mul,neg_neg] using (shifted h (halfPeriod B)).neg

theorem Pattern.even (h : Pattern B w a b) (hm : 0 < B.m) :
    Tendsto (evenPart B w) atTop (𝓝 a) := by
  have u := (Tendsto.add h (h.clean hm)).div_const (2:ℂ)
  rw [add_neg_cancel,zero_div] at u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [←tendsto_zero_iff_norm_tendsto_zero]
  apply (remove_unit (rotate_norm B)).mp
  exact u.congr' (Eventually.of_forall fun t => by simp only [evenPart]; ring)

theorem Pattern.odd (h : Pattern B w a b) (hm : 0 < B.m) :
    Tendsto (oddPart B w) atTop (𝓝 b) := by
  have u := (Tendsto.sub h (h.clean hm)).div_const (2:ℂ)
  rw [show (b - -b)/2 = b by ring] at u
  exact u.congr' (Eventually.of_forall fun t => by simp only [oddPart]; ring)

#print axioms turn
#print axioms remove_unit
#print axioms Pattern.even
#print axioms Pattern.odd
end Family
end Order

end ADM.Quantum.Response
