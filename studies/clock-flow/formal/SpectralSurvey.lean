import ClockFlow.RealFit
import ClockFlow.TwoLifts

/-! Data for the noise transfer. Parseval supplies the angular and
real residual budgets. The low coefficients and sup chord can also
be checked directly. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

structure Survey (T : ℝ → ℝ) (b ε : ℝ) where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  bc : |b| ≤ 3
  cont : Continuous T
  coefficients : Bound A B C D
  pins : Pins A B C D ε
  chord : ∀ y, chord2 (T y) (y+b) ≤ D^2
  measured : energy (fun y => (restOnLine T b A B C y)^2) ≤ 1000000*ε^2

structure Accuracy (ε r : ℝ) : Prop where
  scale : Size r
  nonneg : 0 ≤ ε
  resolution : 1000000000*ε ≤ r^5

namespace Survey
variable {T : ℝ → ℝ} (h : Survey T b ε)

theorem tight (w : Accuracy ε r) : 10000*h.D ≤ r^3 := by
  have p := w.scale.pos
  have q := h.pins.nonneg
  have k : (10000*h.D)^3 ≤ (r^3)^3 := by
    have j := pow_le_pow_left₀ (mul_nonneg (by norm_num) w.nonneg) w.resolution 2
    linarith only [j,h.pins.chord,
      mul_le_mul_of_nonneg_right w.scale.small (pow_nonneg p.le 9),pow_nonneg p.le 9]
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) k

theorem unit (p : y ∈ Set.Icc (-1:ℝ) 5) :
    |T y| ≤ 9 ∧ |T y-(y+b)| ≤ 50*h.D := by
  have k := clamp_abs y h.bc
  rw [clamp_eq p] at k
  exact displacement h.pins.nonneg h.pins.initial k (h.chord _)

include h in
theorem test (w : Accuracy ε r) (p : y ∈ Set.Icc (-1:ℝ) 5) :
    |T y-(y+b)| ≤ r^3/200 := by linarith [(h.unit p).2,h.tight w]

def correction (t : ℝ) := smooth h.A h.B h.C b t

theorem drift (w : Accuracy ε r) {t : ℝ} (k : |b-t| ≤ r^3/2) :
    Drift r (h.correction t) := by
  have d := h.tight w
  have p := w.scale.pos
  constructor
  · intro y
    apply (abs_add_le _ _).trans
    linarith [h.coefficients.short (clamp_abs y h.bc),pow_nonneg p.le 3]
  intro x y
  unfold correction smooth
  rw [add_sub_add_left_eq_sub]
  apply (h.coefficients.slope (clamp_abs x h.bc) (clamp_abs y h.bc)).trans
  rw [add_sub_add_right_eq_sub]
  exact mul_le_mul (by linarith [h.pins.nonneg]) (clamp_lip _ _) (abs_nonneg _) (by positivity)

theorem mistake (w : Accuracy ε r) (t : ℝ) (p : y ∈ Set.Icc (-1:ℝ) 5) :
    (residue T (h.correction t) t y)^2 ≤
      2200*(restOnLine T b h.A h.B h.C y)^2 + 5000000*ε^2 := by
  have k := clamp_abs y h.bc
  rw [clamp_eq p] at k
  have m : (y+b)^2 ≤ 64 := by linarith [pow_le_pow_left₀ (abs_nonneg _) k 2,sq_abs (y+b)]
  let d := restOnLine T b h.A h.B h.C y
  let c := T y*(1+(y+b)^2)/4*chord2 (T y) (y+b)
  have c1 : |c| ≤ 1500*ε := by
    have z := h.chord y
    have g : 0 ≤ chord2 (T y) (y+b) := by unfold chord2; positivity
    have m1 : |T y*(1+(y+b)^2)/4| ≤ 150 := by
      rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+(y+b)^2),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      nlinarith [mul_le_mul (h.unit p).1 (by linarith : 1+(y+b)^2 ≤ 65)
        (by positivity) (by norm_num)]
    unfold c
    rw [abs_mul,abs_of_nonneg g]
    linarith [mul_le_mul m1 (z.trans (h.pins.square w.nonneg)) g (by norm_num)]
  have c2 : c^2 ≤ 2250000*ε^2 := by linarith [sq_abs c,pow_le_pow_left₀ (abs_nonneg _) c1 2]
  have e : residue T (h.correction t) t y = (1+(y+b)^2)/2*d+c := by
    unfold residue correction smooth
    rw [clamp_eq p]
    have j := chart_identity (y+b) (T y) h.A h.B h.C
    unfold d c restOnLine
    linarith
  have u : ((1+(y+b)^2)/2)^2 ≤ 1100 := by nlinarith [sq_nonneg (y+b)]
  rw [e]
  change _ ≤ 2200*d^2+_
  linarith only [sq_nonneg ((1+(y+b)^2)/2*d-c),c2,
    mul_le_mul_of_nonneg_right u (sq_nonneg d),sq_nonneg ε]

end Survey
end ClockFlow.Calibration
