import ClockFlow.SpectralSurvey

/-! A tilted difference has the same drift on both branches.
Its maximum and minimum force the shift itself into calibration. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

variable {T V f : ℝ → ℝ}

structure PairRead (f T V : ℝ → ℝ) (a b : ℝ) : Prop where
  norm : f 1 = 1
  zero : f 0 = 0
  label : f a = b
  continuous : Continuous f
  mono : StrictMono f
  mf : Monotone T
  mr : Monotone V
  first : ∀ x, T (f x) = f (x+a)
  second : ∀ x, V (f x) = f (x-1)

namespace PairRead
variable (g : Ratio a) (l : PairRead f T V a b) (w : Accuracy ε r)
include g l w

theorem cap (j : Survey V (-1) ε) : f (a+1) ≤ 4 ∧ 1 ≤ b ∧ b ≤ 3 := by
  have k := w.scale.one
  have s := (abs_le.mp (j.test w (y := 5/2) ⟨by norm_num,by norm_num⟩)).1
  have t := (abs_le.mp (j.test w (y := 4) ⟨by norm_num,by norm_num⟩)).1
  have d : f 2 ≤ 5/2 := by
    by_contra! v
    have h := l.mr v.le
    rw [l.second,show (2:ℝ)-1=1 by norm_num,l.norm] at h
    linarith
  have u : f 3 ≤ 4 := by
    by_contra! v
    have h := l.mr v.le
    rw [l.second,show (3:ℝ)-1=2 by norm_num] at h
    linarith
  exact ⟨(l.mono.monotone (by linarith [g.upper] : a+1 ≤ 3)).trans u,
    by rw [← l.label,← l.norm]; exact l.mono.monotone g.lower.le,
    by rw [← l.label]; exact (l.mono.monotone g.upper.le).trans (by linarith)⟩

theorem locked (h : Survey T b ε) (j : Survey V (-1) ε) : |b-a| ≤ r^3/2 := by
  let k := (1+b)/(1+a)
  have tie : k*(1+a) = 1+b := div_mul_cancel₀ _ (by linarith [g.pos])
  let e (x : ℝ) := f x-k*x
  have v (x : ℝ) (p : Band a x) : |e (turn a x)-e x-(k-1)| ≤ r^3/200 := by
    have m : f x ∈ Set.Icc (-1:ℝ) 5 :=
      ⟨by linarith [l.mono.monotone p.1,l.zero],
       by linarith [l.mono.monotone p.2,(l.cap g w j).1]⟩
    unfold turn e
    split
    · have z := h.test w m
      rw [l.first] at z
      convert z using 2
      linarith
    · have z := j.test w m
      rw [l.second] at z
      convert z using 2
      ring
  have m : (Set.Icc (0:ℝ) (a+1)).Nonempty := ⟨0,le_rfl,by linarith [g.pos]⟩
  have c : Continuous e := l.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨u,p,d⟩ := isCompact_Icc.exists_isMaxOn m c.continuousOn
  obtain ⟨z,q,i⟩ := isCompact_Icc.exists_isMinOn m c.continuousOn
  have low : e (turn a u) ≤ e u := d (Band.step p g)
  have high : e z ≤ e (turn a z) := i (Band.step q g)
  have bnd : |k-1| ≤ r^3/200 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (v u p)).1,(abs_le.mp (v z q)).2]
  rw [show b-a=(k-1)*(1+a) by linarith,abs_mul,abs_of_pos (by linarith [g.pos] : 0 < 1+a)]
  apply le_trans (mul_le_mul bnd (by linarith [g.upper] : 1+a ≤ 3)
    (by linarith [g.pos]) (by linarith [abs_nonneg (k-1)]))
  linarith [pow_nonneg w.scale.pos.le 3]

end PairRead
end ClockFlow.Calibration
