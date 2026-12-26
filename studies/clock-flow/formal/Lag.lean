import ClockFlow.Counterweight

/-! A physical vector reaching the detector k steps sooner than the
source, and a source vector with the same stationary projection. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

structure Lag (C : Source H) (l k : ℕ) extends Window q l k where
  y : Y
  z : Y
  match0 : C.g z = H.P y
  apart : ∀ n j, k+j ≤ n → C.B n ((H.T.toLinearMap^j) y) = 0

namespace Source
variable (C)
def mirror := (H.lift C.e).mirror H.pos H.small
def port : Port C.mirror Y := C.detectors.port H.pos H.small
def orbit (y : Y) (j : ℕ) := (H.lift C.e).shift j (pair (H.Q y) 0)

theorem reverse (y : Y) (n j : ℕ) (a : j ≤ 2*n) :
    C.mirror.R n (C.orbit y j) = C.orbit y (2*n-j) :=
  ((H.lift H.Q).mirror H.pos H.small).flip y n j a

theorem source (z : Y) (j : ℕ) :
    C.orbit (C.A (H.P z)) j = C.mirror.v z j := rfl

theorem orbit_norm (y : Y) (j : ℕ) : ‖C.orbit y j‖ = ‖H.Q y‖ := by
  rw [orbit,LinearIsometryEquiv.norm_map,pair_norm]

theorem stable (i : Y) (n : ℕ) : ‖C.mirror.v i n‖ = ‖C.e i‖ := by
  rw [← C.source,C.orbit_norm]
  rfl

theorem orbit_inner (x y : Y) (j : ℕ) :
    inner ℝ (C.mirror.v x 0) (C.orbit y j) =
      inner ℝ (C.e x) (op H.T.toLinearMap j (H.Q y)) := by
  have a : C.mirror.v x 0 = (H.lift C.e).v x := by
    change (H.lift C.e).shift (↑(0:ℕ)) _ = _
    rw [Nat.cast_zero,Lift.zero]
  rw [a,H.overlap C.e (fun _ => H.Q_zero _),apply_op]
  have e := (H.lift H.Q).read y j
  rw [H.back _ (fun _ => H.Q_zero _)] at e
  exact congrArg (inner ℝ (C.e x)) e

theorem available (x : Y) (n j : ℕ) (h : j ≤ 2*n) (k : ℕ)
    (a : k ≤ j) (b : k+j ≤ 2*n)
    (sep : ∀ r, k+r ≤ n → C.B n ((H.T.toLinearMap^r) x) = 0) :
    C.port.reduce n (C.mirror.reflect n (C.orbit x j)) =
      -Mirror.weight q n j • C.B n (H.P x) := by
  suffices ∀ l, l ≤ n → k ≤ l →
      C.port.reduce n (C.mirror.reflect n (C.orbit x l)) =
        -Mirror.weight q n l • C.B n (H.P x) by
    by_cases s : j ≤ n
    · exact this j s a
    have g : C.mirror.reflect n (C.orbit x j) =
        C.mirror.reflect n (C.orbit x (2*n-j)) := by
      rw [Mirror.reflect_def,Mirror.reflect_def,← C.reverse x n j h,C.mirror.twice,add_comm]
    rw [g,this _ (by omega) (by omega),Mirror.weight,Mirror.weight,Nat.sub_sub_self h,add_comm]
  intro l hl hk
  have t := Distance.vanish_act H.T.toLinearMap (C.B n).toLinearMap x (n-l)
    (fun r hr => sep r (by omega))
  have f : H.P x+H.Q x = x := by rw [H.Q_def,add_sub_cancel]
  have u := (H.lift H.Q).lower H.pos H.small x n l hl
  rw [H.back _ (fun _ => H.Q_zero _)] at u
  have m : C.port.L n (C.mirror.reflect n (C.orbit x l)) =
      (2:ℝ) • Distance.act H.T.toLinearMap (n-l) (H.Q x) := u
  rw [← f,add_ground (T := H.T.toLinearMap) (H.zero x),map_add,map_smul,
    add_eq_zero_iff_neg_eq] at t
  change -(Distance.wave (n-l) (pole q) • C.B n (H.P x)) = C.B n _ at t
  change q^n • C.B n (C.port.L n _) = _
  rw [m,map_smul,← t,reflect_weight H.pos hl]
  module

end Source
end ClockFlow.Persistent
