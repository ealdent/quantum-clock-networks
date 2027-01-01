import LapseShellLattice

/-! # A two-quadrature form and its discrete flux estimate -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Two (E : Type) := E × E

def realPair (x y : E) := (⟪x,y⟫_ℂ).re
def pairing (x y : Two E) := realPair x.1 y.1 + realPair x.2 y.2
def power (x : Two E) : ℝ := ‖x.1‖^2 + ‖x.2‖^2

omit [InnerProductSpace ℂ E] in
theorem power_nonneg (x : Two E) : 0 ≤ power x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem flip (x y : E) : realPair x y = realPair y x :=
  inner_re_symm (𝕜:=ℂ) x y

theorem pairing_flip (x y : Two E) : pairing x y = pairing y x :=
  congrArg₂ (· + ·) (flip _ _) (flip _ _)

theorem pairing_self (x : Two E) : pairing x x = power x := by
  have hs (z : E) : realPair z z = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  simp only [pairing,power,hs]

theorem pairing_sub (x y z : Two E) : pairing x (y-z) = pairing x y - pairing x z := by
  simp only [pairing,realPair,Prod.fst_sub,Prod.snd_sub,inner_sub_right,Complex.sub_re]
  ring

theorem pair_sq (x y : Two E) : pairing x y ^ 2 ≤ power x * power y := by
  have hb (a b : E) : |realPair a b| ≤ ‖a‖ * ‖b‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have he : |pairing x y| ≤ ‖x.1‖*‖y.1‖+‖x.2‖*‖y.2‖ :=
    (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  refine hh.trans ?_
  unfold power
  nlinarith only [sq_nonneg (‖x.1‖*‖y.2‖-‖x.2‖*‖y.1‖)]

omit [InnerProductSpace ℂ E] in
theorem power_sub (x y : Two E) : power (x-y) ≤ 2 * (power x + power y) := by
  have h (a b : E) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith only [hh,sq_nonneg (‖a‖-‖b‖)]
  simp only [power,Prod.fst_sub,Prod.snd_sub]
  linarith only [h x.1 y.1,h x.2 y.2]

theorem weighted_pair (u v : Two E) (h : ℝ) :
    4 * h * pairing u v ≤ power u + 4*h^2*power v := by
  have hh (a b : E) :
      4 * h * realPair a b ≤ ‖a‖^2 + 4*h^2*‖b‖^2 := by
    have hm : |realPair a b| ≤ ‖a‖ * ‖b‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have h₁ : h * realPair a b ≤ |h| * (‖a‖ * ‖b‖) := (le_abs_self (h * realPair a b)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hm (abs_nonneg h))
    have h₂ := sq_nonneg (‖a‖ - 2 * |h| * ‖b‖)
    have h₃ := congrArg (fun t : ℝ => t * ‖b‖^2) (sq_abs h)
    nlinarith only [h₁,h₂,h₃]
  unfold pairing power
  linarith only [hh u.1 v.1,hh u.2 v.2]

/-- The two components are cosine and sine. The arguments u,v are
the unit-lapse outputs at higher and lower modes. The arguments a,b
are the two quadrature combinations of the adjacent-lapse outputs
on the lower and higher inputs, respectively. -/
def flux (u v a b : Two E) := pairing u a - pairing b v

theorem flux_bound (u v a b : Two E) (h : ℝ) :
    4*h*(power u-power v) ≤ 4*h*flux u v a b + (power u+power v)
      + 4*h^2*(power (u-a)+power (b-v)) := by
  have h₁ := weighted_pair u (u-a) h
  have h₂ := weighted_pair v (b-v) h
  rw [pairing_sub,pairing_self] at h₁
  rw [pairing_sub,pairing_self,pairing_flip v b] at h₂
  unfold flux
  linarith only [h₁,h₂]

#print axioms pair_sq
#print axioms power_sub
#print axioms flux_bound
end ADM.LapseShell
