import ClockFlow.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact grouping of s consecutive interior stages. The same polynomial
acts on the ground and excited spectra, and preserves composition. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module Real
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] {x z : ℝ}

theorem on_axis (z : ℝ) (m : ℕ) : wave m (cosh z) = cosh (m*z) := by
  rw [cosh_eq,exp_neg,exterior (exp_pos z),cosh_eq,exp_neg,exp_nat_mul]

theorem band_fold (h : |x| ≤ 1) (k s : ℕ) : wave k (wave s x) = wave (k*s) x := by
  rw [← cos_arccos (abs_le.mp h).1 (abs_le.mp h).2,on_circle,on_circle,on_circle,
    Nat.cast_mul,mul_assoc]

theorem base_fold (z : ℝ) (k s : ℕ) :
    wave k (wave s (cosh z)) = wave (k*s) (cosh z) := by
  rw [on_axis,on_axis,on_axis,Nat.cast_mul,mul_assoc]

def coarse (T : End ℝ E) (s : ℕ) : End ℝ E where
  toFun := act T s
  map_add' u v := by
    induction s using Nat.twoStepInduction with
    | zero => rfl
    | one => exact map_add T u v
    | more i a b => rw [act,b,a,map_add,act,act]; module
  map_smul' a u := by
    change act T s (a • u) = a • act T s u
    induction s using Nat.twoStepInduction with
    | zero => rfl
    | one => exact map_smul T a u
    | more i h k => rw [act,k,h,map_smul,act]; module

theorem grouped_separation (T B : End ℝ E) (a : E) (s m : ℕ)
    (far : ∀ k ≤ m*s, B ((T^k) a) = 0) :
    ∀ k ≤ m, B (((coarse T s)^k) a) = 0 := by
  suffices ∀ k i : ℕ, i+k*s ≤ m*s → B (((coarse T s)^k) ((T^i) a)) = 0 by
    intro k e
    simpa using this k 0 (by simpa using Nat.mul_le_mul_right s e)
  intro k
  induction k with
  | zero => intro i hi; simpa using far i (by simpa using hi)
  | succ k ih =>
    intro i hi
    rw [Nat.succ_mul] at hi
    rw [pow_succ,End.mul_apply]
    change (B * (coarse T s)^k) (act T s ((T^i) a)) = 0
    apply vanish_act
    intro j hj
    have f := ih (j+i) (by omega)
    rw [pow_add,End.mul_apply] at f
    exact f

namespace Spectrum
variable (S : Spectrum J E (cosh z))

def reduce (s : ℕ) : Spectrum J E (cosh (s*z)) where
  T := coarse S.T s
  P := S.P
  Q := S.Q
  x := fun j => wave s (S.x j)
  band j := bounded (S.band j) s
  ground y := by rw [← on_axis]; exact S.ground_act s y
  excited j y := S.excited_act j s y
  proj := S.proj
  away := S.away
  parseval := S.parseval

theorem compose (k s : ℕ) (y : E) :
    act (coarse S.T s) k y = act S.T (k*s) y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  suffices ‖act (coarse S.T s) k y - act S.T (k*s) y‖^2 = 0 from sq_eq_zero_iff.mp this
  have e (j : J) := (S.reduce s).excited_act j k y
  have b := (S.reduce s).ground_act k y
  simp only [reduce,band_fold (S.band _)] at e b
  rw [← on_axis,base_fold] at b
  rw [S.parseval,map_sub,b,S.ground_act,sub_self,norm_zero,zero_pow (by decide),zero_add]
  exact sum_eq_zero fun j _ => by rw [map_sub,e,S.excited_act,sub_self,norm_zero]; norm_num

end Spectrum
end ClockFlow.Distance
