import Frontiers.time_gauge.many.Edge
import Mathlib.Tactic.FinCases

/-! A two-copy interference statistic. A common scalar and a common time
cancel. The complex number below records both quadratures. A single choice
of detector in the next file reads its real part. -/
namespace SizeRead
open Complex Filter Topology
noncomputable section

abbrev Triple := Fin 3 → ℂ

def mass (a : Triple) : ℝ := ‖a 0‖^2 + ‖a 1‖^2 + ‖a 2‖^2
def cross (a : Triple) : ℂ := 2 * (a 0 * a 2) * star (a 1^2)
def fringe (a : Triple) : ℂ := cross a / (mass a : ℂ)^2

theorem mass_nonneg (a : Triple) : 0 ≤ mass a := by unfold mass; positivity

theorem mass_pos {a : Triple} (h : a ≠ 0) : 0 < mass a := by
  by_contra! n
  have z : ∀ i, ‖a i‖ = 0 := by
    intro i
    have bound : ‖a i‖^2 ≤ ∑ k, ‖a k‖^2 :=
      Finset.single_le_sum (f:=fun k => ‖a k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have e : (∑ k, ‖a k‖^2) = mass a := by simp [Fin.sum_univ_succ,mass,add_assoc]
    exact sq_eq_zero_iff.mp (le_antisymm (bound.trans (e.trans_le n)) (sq_nonneg _))
  exact h (funext fun i => norm_eq_zero.mp (z i))

theorem cont_mass : Continuous mass := by unfold mass; fun_prop

theorem cont_fringe {a : Triple} (h : a ≠ 0) : ContinuousAt fringe a := by
  have b : (mass a : ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (mass_pos h).ne')
  exact ContinuousAt.div (by unfold cross; fun_prop)
    ((continuous_ofReal.comp cont_mass).pow 2).continuousAt b

theorem scale (a : Triple) {c : ℂ} (h : c ≠ 0) :
    fringe (fun i => c * a i) = fringe a := by
  have m : mass (fun i => c * a i) = ‖c‖^2 * mass a := by
    simp only [mass,norm_mul]
    ring
  have r : cross (fun i => c * a i) = ((‖c‖:ℂ)^2)^2 * cross a := by
    simp only [cross,star_pow,star_mul',Complex.star_def]
    rw [← Complex.mul_conj']
    ring
  rw [fringe,m,r,ofReal_mul,mul_pow,ofReal_pow,fringe]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))))

def rotor (x : ℝ) := exp (I * x)

theorem rotor_unit (x : ℝ) : ‖rotor x‖ = 1 := by
  rw [rotor,mul_comm,norm_exp_ofReal_mul_I]

theorem rotor_add (x y : ℝ) : rotor (x+y) = rotor x * rotor y := by
  rw [rotor,ofReal_add,mul_add,exp_add]; rfl

theorem rotor_neg (x : ℝ) : rotor (-x) = star (rotor x) := by
  simp [rotor,← Complex.exp_conj]

theorem rotor_cancel (x : ℝ) : rotor x * rotor (-x) = 1 := by
  rw [← rotor_add,add_neg_cancel,rotor]
  simp

def turnBy (φ : Fin 3 → ℝ) (a : Triple) : Triple := fun i => rotor (φ i) * a i
def bend (φ : Fin 3 → ℝ) := φ 0 + φ 2 - 2 * φ 1

theorem shift (φ : Fin 3 → ℝ) (a : Triple) :
    fringe (turnBy φ a) = rotor (bend φ) * fringe a := by
  have w : rotor (bend φ) = rotor (φ 0) * rotor (φ 2) * star (rotor (φ 1))^2 := by
    rw [bend,sub_eq_add_neg,rotor_add,rotor_add,rotor_neg,two_mul,rotor_add,star_mul',sq]
  have m : mass (turnBy φ a) = mass a := by simp [mass,turnBy,rotor_unit]
  rw [fringe,m,fringe,← mul_div_assoc,w]
  congr 1
  simp only [turnBy,cross,star_pow,star_mul']
  ring

def linearPhase (t : ℝ) : Fin 3 → ℝ := fun i => (i.val:ℝ) * t

theorem common (a : Triple) (t : ℝ) :
    fringe (turnBy (linearPhase t) a) = fringe a := by
  have e : bend (linearPhase t) = 0 := by norm_num [bend,linearPhase]
  rw [shift,e,rotor]
  simp

theorem fringe_norm (a : Triple) :
    ‖fringe a‖ = 2 * ‖a 0‖ * ‖a 2‖ * ‖a 1‖^2 / (mass a)^2 := by
  rw [fringe,cross,norm_div,norm_mul,norm_mul,norm_mul,norm_star,norm_pow,norm_pow,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg a),norm_ofNat]
  ring

theorem fringe_le (a : Triple) : ‖fringe a‖ ≤ 1 / 4 := by
  rw [fringe_norm]
  by_cases h : a = 0
  · simp [h]
  rw [div_le_div_iff₀ (pow_pos (mass_pos h) _) (by norm_num)]
  unfold mass
  nlinarith [sq_nonneg (‖a 0‖^2 + ‖a 2‖^2 - ‖a 1‖^2),
    sq_nonneg ((‖a 0‖ - ‖a 2‖) * ‖a 1‖)]

end
end SizeRead
