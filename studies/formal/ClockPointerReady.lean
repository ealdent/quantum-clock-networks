import Formal.ClockPointerEnergy

/-!
Encoding of the independent settings and readiness of the local
memories. Deterministic preparation is allowed at either site.
The probability of a completed record is a separate parameter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

open scoped Real

def clamp (i : Bool) : Ket Bool where
  amp k := if i = k then 1 else 0
  unit := by simp [weight,apply_ite Complex.normSq]

def coin (p : ℝ) (a : 0 ≤ p) (b : p ≤ 1) : Ket Bool where
  amp k := if k then √p else √(1-p)
  unit := by
    simp only [weight,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,
      Complex.normSq_ofReal]
    rw [← sq,← sq,Real.sq_sqrt a,Real.sq_sqrt (sub_nonneg.mpr b)]
    ring

def fair := coin (1/2) (by norm_num) (by norm_num)

def prob (s : Ket Bool) (i : Bool) := Complex.normSq (s.amp i)

theorem choices (s : Ket Bool) : prob s true + prob s false = 1 := by
  simpa only [prob,weight,Fintype.sum_bool] using s.unit

theorem loaded (p : ℝ) (a : 0 ≤ p) (b : p ≤ 1) : prob (coin p a b) true = p := by
  simp only [prob,coin,if_true,Complex.normSq_ofReal,← sq,Real.sq_sqrt a]

theorem uniform (i : Bool) : prob fair i = 1/2 := by
  have h : prob fair true = 1/2 := loaded _ _ _
  cases i
  · linarith [choices fair]
  exact h

@[simp] theorem clamped (i : Bool) : prob (clamp i) i = 1 := by simp [prob,clamp]

def front (r : Ket Bool) : Option Bool → ℂ
  | none => r.amp false
  | some false => 0
  | some true => r.amp true

def initial (p r : Ket Bool) : Ket Label where
  amp i := p.amp i.1 * front r i.2
  unit := by
    have d : ∑ j, Complex.normSq (front r j) = 1 := by
      rw [Fintype.sum_option,Fintype.sum_bool]
      simp only [front,map_zero,add_zero]
      rw [add_comm]
      exact choices r
    simp only [weight,Fintype.sum_prod_type,map_mul,← mul_sum,d,mul_one]
    exact p.unit

theorem calibrated (p r : Ket Bool) (i : Bool) (j : Option Bool) :
    (initial p r).amp (i,j) = p.amp i * front r j := rfl

end ClockNetwork.Notebook
