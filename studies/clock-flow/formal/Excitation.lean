import ClockFlow.TwoCopies

/-! A stationary subspace and a Hermitian band in an arbitrary real
Hilbert space. Construct the rotation and the physical projection. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Module Prediction Backward Sustained
variable {Y ι : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}

structure Band (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (q : ℝ) where
  T : Y →L[ℝ] Y
  P : Y →L[ℝ] Y
  pos : 0 < q
  small : q < 1
  self : T.toLinearMap.IsSymmetric
  orth : P.toLinearMap.IsSymmetric
  proj : ∀ x, P (P x) = P x
  zero : ∀ x, T (P x) = pole q • P x
  bound : ∀ x, P x = 0 → ‖T x‖ ≤ ‖x‖

namespace Band
variable (H : Band Y q)

def Q := (1 : Y →L[ℝ] Y) - H.P
def S := H.T * H.Q

theorem Q_def (x : Y) : H.Q x = x-H.P x := rfl
theorem Q_zero (x : Y) : H.P (H.Q x) = 0 := by rw [Q_def,map_sub,H.proj,sub_self]

theorem Q_orth (x y : Y) : inner ℝ (H.Q x) y = inner ℝ x (H.Q y) := by
  have a : inner ℝ (H.P x) y = inner ℝ x (H.P y) := H.orth _ _
  rw [Q_def,Q_def,inner_sub_left,inner_sub_right,a]

theorem Q_norm (x : Y) : ‖H.Q x‖ ≤ ‖x‖ := by
  have a : inner ℝ x (H.P x) = ‖H.P x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have w : inner ℝ (H.P x) (H.P x) = inner ℝ x (H.P (H.P x)) := H.orth _ _
    rwa [H.proj,eq_comm] at w
  rw [Q_def]
  nlinarith [norm_sub_sq_real x (H.P x),norm_nonneg x,sq_nonneg ‖H.P x‖]

theorem S_norm : ‖H.S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (H.bound _ (H.Q_zero x)).trans (H.Q_norm x)

theorem projection (x : Y) : H.P (H.T x) = pole q • H.P x := by
  apply ext_inner_right ℝ
  intro y
  have a : inner ℝ (H.P (H.T x)) y = inner ℝ (H.T x) (H.P y) := H.orth _ _
  have b : inner ℝ (H.T x) (H.P y) = inner ℝ x (H.T (H.P y)) := H.self _ _
  have c : inner ℝ (H.P x) y = inner ℝ x (H.P y) := H.orth _ _
  rw [a,b,H.zero,real_inner_smul_left,real_inner_smul_right,c]

theorem commute (x : Y) : H.Q (H.T x) = H.T (H.Q x) := by
  rw [Q_def,Q_def,map_sub,H.zero,H.projection]

theorem S_sym : H.S.toLinearMap.IsSymmetric := by
  intro x y
  have h : inner ℝ (H.T (H.Q x)) y = inner ℝ (H.Q x) (H.T y) := H.self _ _
  change inner ℝ (H.T (H.Q x)) y = inner ℝ x (H.T (H.Q y))
  rw [h,H.Q_orth,H.commute]

variable [CompleteSpace Y]

def root := Classical.choice (partner H.S_norm H.S_sym)
omit [CompleteSpace Y] in
def project : Double Y →L[ℝ] Y := H.Q.comp (PiLp.proj 2 (fun _ : Fin 2 => Y) 0)
omit [CompleteSpace Y] in
theorem project_def (x : Double Y) : H.project x = H.Q (x 0) := rfl

def lift (e : ι → Y) : Lift (Double Y) Y ι where
  U := H.root.rotate H.S_sym
  J := flip
  T := H.T.toLinearMap
  L := H.project
  v i := pair (e i) 0
  fixed i := by change pair (e i) (-0) = _; rw [neg_zero]
  sym := flip_twice
  reverse y := by
    change flip (H.root.forward y) = flip (H.root.forward (flip (flip y)))
    rw [flip_twice]
  project _ := rfl
  orbit y := by
    change H.Q (H.S (y 0)-H.root.R (y 1)) + H.Q (H.S (y 0)-H.root.R (-y 1)) =
      (2:ℝ) • H.T (H.Q (y 0))
    rw [map_neg,← map_add,sub_neg_eq_add,sub_add_add_cancel,
      map_add,show H.S (y 0) = H.T (H.Q (y 0)) from rfl,H.commute,
      show H.Q (H.Q (y 0)) = H.Q (y 0) by rw [H.Q_def (H.Q _),H.Q_zero,sub_zero],two_smul]
  norm y := (H.Q_norm _).trans (first_le y)

end Band
end ClockFlow.Persistent
