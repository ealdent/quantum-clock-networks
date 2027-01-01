import ClockFlow.BandPort

/-! The original data are a normalized Hermitian law, its stationary
projection P, the source projection A and separated ports B n. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Module Prediction Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}

structure Source (H : Band Y q) where
  A : End ℝ Y
  B : ℕ → Y →L[ℝ] Y
  sym : A.IsSymmetric
  proj : ∀ x, A (A x) = A x
  visible : ∀ n, Distance.detector (B n).toLinearMap
  self : ∀ n, (B n).toLinearMap.IsSymmetric
  apart : ∀ n j, j ≤ n → ∀ x, B n ((H.T.toLinearMap^j) (A x)) = 0

namespace Source
variable {H : Band Y q} (C : Source H)

def g (x : Y) := H.P (C.A (H.P x))
def e (x : Y) := H.Q (C.A (H.P x))
def v (x : Y) := H.P x-C.g x
def complete := ∀ y, ∃ x, C.g x = H.P y

theorem sum (x : Y) : C.g x+C.e x = C.A (H.P x) := by
  rw [e,g,H.Q_def,add_sub_cancel]

theorem orth (x y : Y) : inner ℝ (H.P x) (C.e y) = 0 := by
  have a : inner ℝ (H.P x) (C.e y) = inner ℝ x (H.P (C.e y)) := H.orth _ _
  rw [a,e,H.Q_zero,inner_zero_right]

theorem perpendicular (x y : Y) : inner ℝ (C.v x) (C.e y) = 0 := by
  rw [v,g,inner_sub_left,C.orth,C.orth,sub_zero]

theorem covariance (x y : Y) : inner ℝ (C.e y) (C.e x) = inner ℝ (C.g y) (C.v x) := by
  have h := C.sym (C.A (H.P y)) (H.P x)
  change inner ℝ (C.A (C.A (H.P y))) (H.P x) =
    inner ℝ (C.A (H.P y)) (C.A (H.P x)) at h
  rw [C.proj,← C.sum,← C.sum,inner_add_left,inner_add_right,inner_add_left,inner_add_left,
    real_inner_comm (H.P x) (C.e y),real_inner_comm (C.g x) (C.e y)] at h
  rw [v,inner_sub_right]
  have a (i j : Y) : inner ℝ (C.g i) (C.e j) = 0 := C.orth _ _
  linarith [C.orth x y,a x y,a y x]

theorem separated (x : Y) (m : ℕ) :
    C.B m (op H.T.toLinearMap m (C.g x+C.e x)) = 0 := by
  rw [C.sum,apply_op]
  exact Distance.vanish_act _ (C.B m).toLinearMap _ m (fun k l => C.apart _ k l _)

variable [CompleteSpace Y]

def detectors : Lift.Detectors (H.lift C.e) q where
  g := C.g
  B := C.B
  base i := H.zero _
  bounded := C.visible
  apart i n k h := by
    rw [H.back C.e (fun _ => H.Q_zero _),C.sum]
    exact C.apart n k h _

def probability (x : Y) (n : ℕ) := ‖C.B n (C.g x)‖^2/(q^n)^2

theorem bound (x : Y) {b : ℝ} (h : 2*‖C.e x‖^2 < b) :
    ∀ᶠ n in atTop, C.probability x n < b := by
  apply Lift.late H.pos H.small C.detectors x
  change 2*‖pair (C.e x) 0‖^2 < b
  rwa [pair_norm]

def optimal (x : Y) (f : ℕ → ℕ) :=
  Tendsto f atTop atTop ∧ Tendsto (C.probability x ∘ f) atTop (𝓝 (2*‖C.e x‖^2))

variable {C} {x : Y} {f : ℕ → ℕ}

theorem moments (h : C.optimal x f) (y : Y) (m : ℕ) :
    inner ℝ (C.e y) (op H.T.toLinearMap m (C.e x)) = q^m * inner ℝ (C.e y) (C.e x) := by
  rw [← symmetric _ H.self,real_inner_comm,real_inner_comm (C.e x)]
  exact H.force C.e (fun _ => H.Q_zero _) C.detectors x h.1 h.2 y m

end Source
end ClockFlow.Persistent
