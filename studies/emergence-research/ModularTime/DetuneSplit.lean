import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.Detune
open scoped ComplexConjugate

/-- Phase of *half* the relative detuning. -/
def φ (s : ℝ) := Complex.exp ((s:ℂ)*Complex.I)

@[simp] theorem magnitude (s : ℝ) : ‖φ s‖=1 := Complex.norm_exp_ofReal_mul_I s

theorem inverse (t : ℝ) : φ (-t)=conj (φ t) := by
  simp only [φ,← Complex.exp_conj,Complex.ofReal_neg,map_mul,Complex.conj_ofReal,
    Complex.conj_I,neg_mul,mul_neg]

theorem add (s t : ℝ) : φ (s+t)=φ s*φ t := by
  rw [φ,Complex.ofReal_add,add_mul,Complex.exp_add,φ,φ]

@[simp] theorem zero : φ 0=1 := by simp [φ]

theorem halves (x y : ℂ) :
    ‖(x+y)/2‖^2 + ‖(x-y)/2‖^2 = (‖x‖^2+‖y‖^2)/2 := by
  rw [norm_div,norm_div,Complex.norm_ofNat]
  simp only [div_pow, Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  ring

theorem split (Z W x : ℂ) (a : ‖Z‖=1) (b : ‖W‖=1) :
    ‖(Z+W)/2*x‖^2 + ‖(Z-W)/2*x‖^2 = ‖x‖^2 := by
  rw [norm_mul,norm_mul,mul_pow,mul_pow,← add_mul,halves,a,b]
  ring

theorem mixed (Z W A B J : ℂ) (a : ‖Z‖=1) (b : ‖W‖=1) :
    ‖(Z+W)/2 * A - (J*Z+conj J*W)/2 * B‖^2 +
    ‖(Z-W)/2 * A - (J*Z-conj J*W)/2 * B‖^2 =
    (‖A-J*B‖^2+‖A-conj J*B‖^2)/2 := by
  rw [show (Z+W)/2*A-(J*Z+conj J*W)/2*B = (Z*(A-J*B)+W*(A-conj J*B))/2 by ring,
    show (Z-W)/2*A-(J*Z-conj J*W)/2*B = (Z*(A-J*B)-W*(A-conj J*B))/2 by ring,
    halves,norm_mul,norm_mul,a,b,one_mul,one_mul]

theorem average (A B J : ℂ) (unit : ‖J‖=1) :
    (‖A-J*B‖^2+‖A-conj J*B‖^2)/2 =
    ‖A-B‖^2 + (1-J.re)*(‖A‖^2+‖B‖^2-‖A-B‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_sub,map_mul,Complex.normSq_conj,
    ← Complex.sq_norm J,unit,one_pow,one_mul,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

end ModularTime.Detune

