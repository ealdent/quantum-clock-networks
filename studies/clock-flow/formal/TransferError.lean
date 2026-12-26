import ClockFlow.Locked
import ClockFlow.GoldBound

/-! Convert the Fourier data to a real error budget and conclude
the power law on the normalized interval. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

variable {T V f : ℝ → ℝ}

theorem Survey.integrable (h : Survey T b ε) (t : ℝ) :
    IntegrableOn (fun y => (residue T (h.correction t) t y)^2) domain := by
  have d : Continuous (h.correction t) := smooth_cont _ _ _ _ _
  exact ((((h.cont.sub continuous_id).sub continuous_const).sub d).pow 2).integrableOn_Ioc

theorem Survey.bill (h : Survey T b ε) (w : Accuracy ε r) (t : ℝ) :
    energy (fun y => (residue T (h.correction t) t y)^2) ≤ r^10/2 := by
  let R := fun y => (restOnLine T b h.A h.B h.C y)^2
  have c : Continuous R := by
    have l := h.cont
    have n (y : ℝ) : 1+(y+b)^2 ≠ 0 := by positivity
    have p (y : ℝ) : 1+(T y)^2 ≠ 0 := by positivity
    unfold R restOnLine swing realPart low imagPart
    fun_prop (disch := intro y; positivity)
  have i : IntegrableOn (fun y => 2200*R y) domain :=
    c.integrableOn_Ioc.const_mul _
  have j : IntegrableOn (fun _ => 5000000*ε^2) domain :=
    integrableOn_const (by rw [domain,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply (setIntegral_mono_on (h.integrable t) (i.add j) measurableSet_Ioc
    (fun y d => h.mistake w t ⟨d.1.le,d.2⟩)).trans
  simp only [Pi.add_apply]
  rw [integral_add i j,integral_const_mul,setIntegral_const,smul_eq_mul,
    domain,Real.volume_real_Ioc]
  have d : (∫ y in Set.Ioc (-1:ℝ) 5, R y) ≤ 1000000*ε^2 := h.measured
  norm_num
  linarith only [d,pow_le_pow_left₀ (mul_nonneg (by norm_num) w.nonneg) w.resolution 2,sq_nonneg ε]

namespace PairRead
variable (g : Ratio a) (l : PairRead f T V a b) (w : Accuracy ε r)
include g l w

def fitted (h : Survey T b ε) (j : Survey V (-1) ε) (g : Ratio a)
    (l : PairRead f T V a b) (w : Accuracy ε r) : Lifts f a r where
  forward := T
  reverse := V
  p := h.correction a
  q := j.correction (-1)
  slow_p := h.drift w (l.locked g w h j)
  slow_q := j.drift w (by rw [sub_self,abs_zero]; have := w.scale.pos; positivity)
  continuous := l.continuous
  inc := l.mono.monotone
  zero := l.zero
  unit := l.norm
  cap := (l.cap g w j).1
  first := l.first
  second := l.second
  mono_p := l.mf
  mono_q := l.mr
  hp := h.cont
  hq := j.cont
  cp := smooth_cont _ _ _ _ _
  cq := smooth_cont _ _ _ _ _
  test := by
    rw [energy,integral_add (h.integrable _) (j.integrable _)]
    exact (add_le_add (h.bill w _) (j.bill w _)).trans (add_halves _).le

theorem stability (h : Survey T b ε) (j : Survey V (-1) ε) (p : Band a x) :
    |f x-x| ≤ 12000*r^2 :=
  (fitted h j g l w).fifth g w.scale p

end PairRead
end ClockFlow.Calibration
