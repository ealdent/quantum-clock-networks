import ClockFlow.Suppression
import ClockFlow.TurnCost
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Hilbert-space reduction of the two ordered experiments. Work
over the reals, using the real part of a complex inner product. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

open InnerProductSpace

/-- y is ‖BAx‖/‖Bx‖, H is -log(‖ABx‖/‖Bx‖). -/
structure Trial (p q H b r f k c m y D : ℝ) extends Turn q b r f k c m where
  pos : 0 ≤ p
  volume : 0 < y
  ceiling : y^2*r ≤ 1
  distance : 0 ≤ D
  energy : 128 ≤ H → H*c + 2*D ≤ p+5*eps H
  reverse : y^2*r ≤ f+D+(k-1)^2*r+2*(k-1)*eps H

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {A B : G →ₗ[ℝ] G} {ξ : G}

structure FilterPair (A B : G →ₗ[ℝ] G) : Prop where
  self : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)
  unit : ∀ u, ‖A u‖ ≤ ‖u‖
  back : ∀ u v, inner ℝ (B u) v = inner ℝ u (B v)
  low : ∀ u, ‖B u‖^2 ≤ inner ℝ u (B u)
  high : ∀ u, inner ℝ u (B u) ≤ ‖u‖^2

theorem numerator (a : FilterPair A B) (w u : G) :
    ‖w-B u‖^2 ≤ ‖w‖^2-inner ℝ w (B w)+‖u-w‖^2 := by
  have j := a.high (u-w)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← a.back u w,real_inner_comm (B u)] at j
  rw [norm_sub_sq_real]
  linarith only [j,a.low u,real_inner_comm w (B u),real_inner_comm u (B u)]

theorem compare (l : Turn q b r f k c m) (a : FilterPair A B)
    (z : ‖ξ‖=1) (o : 0 ≤ p) (j : 0 < y)
    (e : inner ℝ ξ (B ξ)=b) (w : ‖B ξ‖^2=r)
    (g : ‖B ξ‖^2-inner ℝ (B ξ) (B (B ξ))=f)
    (n : ‖A (B ξ)‖=eps H*‖B ξ‖) (i : ‖B (A ξ)‖^2=y^2*r)
    (s : MatrixLaw p c H (‖ξ-A ξ‖^2)) :
    Trial p q H b r f k c m y (‖ξ-A ξ-k • B ξ‖^2) := by
  have d : ‖B ξ‖ ≤ 1 := by nlinarith [l.unit,l.b_le,l.unit_c,w]
  have h : k*‖B ξ‖ ≤ 1 := by
    have v := l.angle
    rw [← w,← mul_pow] at v
    nlinarith [l.unit_c]
  have u : |inner ℝ (A ξ) (B ξ)| ≤ eps H*‖B ξ‖ := by
    rw [a.self,← n]
    simpa [z] using abs_real_inner_le_norm ξ (A (B ξ))
  have t : ‖ξ-A ξ-k • B ξ‖^2=‖ξ-A ξ‖^2-c+2*k*inner ℝ (A ξ) (B ξ) := by
    rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_left,e,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,w,l.angle]
    linarith only [l.overlap]
  refine ⟨l,o,j,?_,sq_nonneg _,?_,?_⟩
  · rw [← i]
    have v := a.unit ξ
    rw [z] at v
    exact ((a.low _).trans (a.high _)).trans (by nlinarith [norm_nonneg (A ξ)])
  · intro high
    have v := suppress high s
    unfold center at v
    have y' := (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) u)
      (show 0 ≤ k by linarith [l.one]))
    rw [mul_left_comm k] at y'
    have x' := mul_le_mul_of_nonneg_left h (eps_pos H).le
    rw [t]
    linarith only [y',x',v,mul_nonneg (eps_pos H).le l.cpos.le]
  have v := numerator a (B ξ) (ξ-A ξ)
  rw [map_sub,sub_sub_cancel,g,norm_sub_sq_real,inner_sub_left,e,w,i] at v
  have t' := (abs_le.mp (u.trans (mul_le_of_le_one_right (eps_pos H).le d))).1
  rw [t]
  linarith only [v,l.angle,l.scale,mul_le_mul_of_nonneg_left t' (sub_nonneg.mpr l.one)]

end ClockFlow.Rare
