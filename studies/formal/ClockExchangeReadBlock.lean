import Formal.ClockExchangeReadAverage

/-!
If the common phase average leaves only the diagonal
and exchange positions on the occupied support, each
ordered pair contributes at most its absolute signal
to the difference of the two acceptance probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {d : J → Z → ℂ}

def Clears (d : J → Z → ℂ) (ρ : Mat Z) :=
  ∀ x y : Z × Z, x ≠ y → y ≠ x.swap → ρ y.1 x.1 ≠ 0 → ρ y.2 x.2 ≠ 0 →
    multiplier (fun k => tag (d k)) y x = 0

theorem scale (a : Effect M) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z)
    {c : ℝ} (b : 0 ≤ c) :
    (component M x x.swap * (c * (2*Complex.I*(flux F s ρ x.1 x.2:ℂ)))).re ≤
      c * signal F ρ s x := by
  by_cases u : x = x.swap
  · have v : x.1 = x.2 := congrArg Prod.fst u
    simp [flux,signal,angle,v]
  refine (Complex.re_le_norm _).trans ?_
  simp only [norm_mul,Complex.norm_I,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg b,flux,abs_of_nonneg (sq_nonneg ‖ρ x.1 x.2‖)]
  have e : 0 ≤ signal F ρ s x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have g := mul_le_mul_of_nonneg_right (bound a u) (mul_nonneg b e)
  unfold signal at *
  linarith only [g]

omit [Fintype Z] in
theorem killed (g : Clears d ρ) (F : Z → ℝ) (t s : ℝ) {x y : Z × Z}
    (r : y ≠ x.swap) :
    multiplier (fun k => tag (d k)) y x *
      (twins F ρ t s true y x - twins F ρ t s false y x) = 0 := by
  by_cases u : x=y
  · subst y;obtain ⟨i,j⟩ := x;rw [diagonal,diagonal,sub_self,mul_zero]
  by_cases v : ρ y.1 x.1 = 0
  · simp [twins,Matrix.kroneckerMap_apply,entry,v]
  by_cases w : ρ y.2 x.2 = 0
  · simp [twins,Matrix.kroneckerMap_apply,entry,w]
  rw [g x y u r v w,zero_mul]

theorem averaged_bound (h : State ρ) (a : Effect M) (p : ∀ k, UnitPhases (d k))
    (g : Clears d ρ) (F : Z → ℝ) (t s : ℝ) :
    ∑ k, (BinaryStates.probability M (twins F (rotate (d k) ρ) t s true) -
          BinaryStates.probability M (twins F (rotate (d k) ρ) t s false)) ≤
      (Fintype.card J:ℝ) * contrast F ρ s := by
  simp only [twin_rotate,average_diff,contrast,mul_sum]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  rw [sum_eq_single_of_mem (i,j).swap (mem_univ _)]
  · rw [same (fun k => tag_unit (p k)) _ _ (fun _ => mul_comm ..),
      show (i,j).swap = (j,i) from rfl,antisymmetric F h]
    have f := scale a F ρ s (i,j) (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    rw [Complex.ofReal_natCast] at f
    exact f
  intro y _ r
  rw [killed g F t s r,mul_zero,Complex.zero_re]

end ClockNetwork.ExchangeRead
