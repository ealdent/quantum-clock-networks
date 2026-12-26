import ClockFlow.LagRows

/-! Error of the earlier stationary prediction. One term is the
distance to the nested fit, the other is exponentially small. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

def Source.residual (C : Source H) (x : Y) (k : ℕ) :=
  q^k • C.v x - op H.T.toLinearMap k (C.e x)

namespace Lag
variable (A : Lag C l k)

omit [CompleteSpace Y] in
include A in
theorem total : coeff q l k + coeff q l (l-k) ≤ 1 := by
  have a := A.toWindow.left_eq
  have b := A.toWindow.right_eq
  have p := A.pos
  have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ p.le A.small.le (n := k)))
    (sub_nonneg.mpr (pow_le_one₀ p.le A.small.le (n := l-k)))
  have d := A.room
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+q^l by positivity)
  have v : q^l = q^k*q^(l-k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  linarith only [h,a,b,v]

theorem row_bound : ‖A.forward 0‖ ≤ ‖H.Q A.y‖ + ‖C.e A.z‖ := by
  have p := A.toWindow.bounds k
  have t := A.toWindow.bounds (l-k)
  unfold forward
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [C.orbit_norm,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg p.1,abs_of_nonneg t.1,C.stable,C.stable]
  linarith [mul_le_mul_of_nonneg_right A.total (norm_nonneg (C.e A.z))]

def distance (x : Y) := ‖C.mirror.v x 0 - A.family.fit (l-1) x‖

theorem incident (x : Y) :
    |inner ℝ (C.mirror.v x 0) (A.forward 0)| ≤ A.distance x*(‖H.Q A.y‖+‖C.e A.z‖) := by
  have h : A.forward 0 ∈ A.family.rows (l-1) := by
    apply Submodule.subset_span
    right
    have p := A.length
    exact ⟨0,by omega,Or.inl rfl⟩
  have b := ((A.family.rows (l-1)).mem_orthogonal' _).mp (A.family.fit_mem _ x) _ h
  have d := abs_real_inner_le_norm (C.mirror.v x 0 - A.family.fit (l-1) x) (A.forward 0)
  rw [inner_sub_left,b,sub_zero] at d
  exact d.trans (mul_le_mul_of_nonneg_left A.row_bound (norm_nonneg _))

theorem dot (x : Y) :
    inner ℝ (C.mirror.v x 0) (C.mirror.v A.z 0) = inner ℝ A.y (C.v x) := by
  rw [← C.source A.z,C.orbit_inner,op,End.one_apply]
  change inner ℝ (C.e x) (C.e A.z) = _
  rw [real_inner_comm,C.covariance,A.match0]
  have a : inner ℝ (H.P A.y) (C.v x) = inner ℝ A.y (H.P (C.v x)) := H.orth _ _
  rw [a,Source.v,Source.g,map_sub,H.proj,H.proj]

theorem shifted (x : Y) :
    inner ℝ (C.mirror.v x 0) (C.orbit A.y k) =
      inner ℝ A.y (op H.T.toLinearMap k (C.e x)) := by
  rw [C.orbit_inner,← symmetric _ H.self,real_inner_comm,H.Q_def,inner_sub_left]
  have p : inner ℝ (H.P A.y) (op H.T.toLinearMap k (C.e x)) = 0 := by
    rw [← symmetric _ H.self,eigen _ (show H.T.toLinearMap (H.P A.y) = _ from H.zero _),
      real_inner_smul_left,C.orth,mul_zero]
  rw [p,sub_zero]

end Lag
end ClockFlow.Persistent
