import ClockFlow.PersistentSource

/-! End-to-end backward rigidity. The source sees the stationary
space. A cut contains degree k from the source and is at least n+1
steps away from B (k+n), for every n. -/
noncomputable section
namespace ClockFlow.Persistent.Source
open Module Backward Sustained
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {x : Y} {f : ℕ → ℕ}

def signal (h : C.optimal x f) : Signal Y q where
  T := H.T.toLinearMap
  v := C.v x
  e := C.e x
  pos := H.pos
  small := H.small
  sym := H.self
  base := by
    change H.T (H.P x-H.P (C.A (H.P x))) = _
    rw [map_sub,H.zero,H.zero,← smul_sub]
    rfl
  orth := C.perpendicular _ _
  moment n := by
    rw [← real_inner_self_eq_norm_sq]
    exact moments h _ n

def reading (h : C.optimal x f) : Reading (signal h) where
  w := C.g x
  B n := (C.B n).toLinearMap
  base := H.zero _
  sym := C.self
  proj := C.visible
  far := C.separated x

def access (h : C.optimal x f) {k : ℕ} {y z : Y} (hz : C.g z = H.P y)
    (sep : ∀ n, C.B (k+n) (op H.T.toLinearMap n y) = 0) : (reading h).Early k y where
  g := C.g z
  b := C.e z
  base := H.zero _
  crossGround := C.orth _ _
  crossBand := by rw [real_inner_comm]; exact C.perpendicular _ _
  match0 := C.covariance _ _
  matchAll := moments h z
  boundedX m := H.wave _ (by rw [hz,map_sub,H.proj,sub_self]) m
  boundedB m := H.wave _ (H.Q_zero _) m
  source := C.separated z
  early := sep

structure Cut (C : Source H) (k : ℕ) (U : End ℝ Y) : Prop where
  proj : Distance.detector U
  near : ∀ z, U (op H.T.toLinearMap k (C.A z)) = op H.T.toLinearMap k (C.A z)
  far : ∀ n j, j ≤ n → ∀ y, C.B (k+n) ((H.T.toLinearMap^j) (U y)) = 0

theorem rigidity (h : C.optimal x f) (full : C.complete)
    {k : ℕ} {U : End ℝ Y} (d : C.Cut k U) :
    U (Distance.wave k (pole q) • C.g x+q^k • C.v x) =
      op H.T.toLinearMap k (C.A (H.P x)) := by
  obtain ⟨z,hz⟩ := full (U ((signal h).D k))
  have a : (reading h).Early k (U ((signal h).D k)) := access h hz (by
    intro n
    rw [apply_op]
    exact Distance.vanish_act _ (C.B _).toLinearMap _ n (fun j hj => d.far n j hj _))
  have start : U (op H.T.toLinearMap k (C.g x+C.e x)) = op H.T.toLinearMap k (C.g x+C.e x) := by
    rw [C.sum]
    exact d.near _
  rw [← C.sum]
  exact Reading.recover_vector h.1 (show (reading h).optimal f from h.2) k U d.proj a start

end ClockFlow.Persistent.Source
