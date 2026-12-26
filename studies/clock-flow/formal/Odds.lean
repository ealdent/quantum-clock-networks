import ClockFlow.LagRows

/-! Keeping the stationary component in the finite optimization
replaces a raw late probability by its odds. This calibration is
exactly constant at every distance in the extremal model. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

omit [CompleteSpace Y] in
theorem odds_bound {s t R : ℝ} (p : 0 < s) (r : 0 < t) (B : End ℝ Y)
    (h : Distance.detector B) (g y : Y) (a : inner ℝ g y = 0)
    (b : s • B y = -t • B g) (v : ‖y‖^2 ≤ R) :
    t^2*‖B g‖^2*‖g‖^2 ≤ s^2*R*(‖g‖^2-‖B g‖^2) := by
  by_cases w : g = 0
  · simp [w]
  have u : 0 ≤ R := (sq_nonneg _).trans v
  have q := norm_pos_iff.mpr w
  let d := t^2*‖g‖^2+s^2*R
  let z := (s^2*R) • g - (t*‖g‖^2) • s • y
  have m : B z = d • B g := by
    unfold z d
    rw [map_sub,map_smul,map_smul,map_smul,b]
    module
  have k := h.bound z
  rw [m,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at k
  have j : ‖z‖^2 ≤ (s^2*R)*‖g‖^2*d := by
    unfold z d
    rw [norm_sub_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,a,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ (t*‖g‖^2*s)^2 by positivity)]
  have c := k.trans j
  have e : 0 < d := by unfold d; positivity
  rw [pow_two d,mul_assoc,mul_comm _ d] at c
  have l := le_of_mul_le_mul_left c e
  unfold d at l
  linarith

namespace Source

def offer (C : Source H) (x : Y) (n : ℕ) :=
  (1+q^(2*n))*C.probability x n*‖C.g x‖^2 / (2*(‖C.g x‖^2-‖C.B n (C.g x)‖^2))

theorem excited (C : Source H) (x : Y) (n : ℕ) (z : Double Y) :
    inner ℝ (C.g x) (C.port.L n z) = 0 := by
  let w := (H.lift C.e).shift (-(n:ℤ)) z
  change inner ℝ (H.P (C.A (H.P x))) (H.Q (w 0)) = 0
  rw [← H.Q_orth,H.Q_def,H.proj,sub_self,inner_zero_left]

end Source
namespace Lag
variable (A : Lag C l k)

theorem offered (x : Y) {n : ℕ} (p : 0 < n) :
    C.offer x n ≤ A.family.score n x := by
  let u := A.family.reflect n (A.family.fit (2*n-1) x)
  have v : q^n • C.B n (C.port.L n u) = -(1+q^(2*n)) • C.B n (C.g x) :=
    A.family.access C.port A.valid x (show 2*n-1+1 = 2*n by omega)
  have r := H.pos
  have w := odds_bound (pow_pos r n) (by positivity : 0 < 1+q^(2*n))
    (C.B n).toLinearMap (C.visible n) (C.g x) (C.port.L n u) (C.excited x n u) v
    (pow_le_pow_left₀ (norm_nonneg _) (C.port.contract n u) 2)
  simp only [ContinuousLinearMap.coe_coe] at w
  change C.offer x n ≤ ‖u‖^2/(2*(1+q^(2*n)))
  rw [Source.offer,Source.probability]
  by_cases b : ‖C.B n (C.g x)‖^2 < ‖C.g x‖^2
  · have a := sub_pos.mpr b
    field_simp
    linarith only [w]
  have a : ‖C.B n (C.g x)‖^2 ≤ ‖C.g x‖^2 := (C.visible n).bound _
  rw [sub_eq_zero.mpr (le_antisymm (le_of_not_gt b) a),mul_zero,div_zero]
  positivity

end Lag
end ClockFlow.Persistent
