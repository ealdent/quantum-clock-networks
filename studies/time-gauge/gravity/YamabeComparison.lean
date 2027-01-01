import YamabeSeparation

/-! A shift plus a normal conformal velocity has the same conformal class
as the corresponding pure shift. The proof uses transported metric probes,
without assuming a chosen conformal multiplier or lapse primitive. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (MovingAt)

/-- The spatial flow has material curves and permits a pure pullback
trajectory through any metric and scalar at any requested time. -/
structure CompleteShift (X : ℝ → Vec R) : Prop where
  covers : Covers X
  through : ∀ (t : ℝ) (z : Q), ∃ Y : ℝ → Q, Moves X Y ∧ Y t = z

theorem shear_complete (p : Shear.Profile) : CompleteShift (shearing p) := by
  refine ⟨shear_covers p,fun t z => ?_⟩
  exact ⟨_,shear_moves p (Shear.pull p (-t) z),by
    rw [Shear.pull_add,add_neg_cancel,Shear.pull_zero]⟩

def Drifts (Z : ℝ → Q) (c : ℝ) (N : ℝ → R) (X : ℝ → Vec R) : Prop :=
  ∀ t, MovingAt Z c (N t) (X t) t

variable {X : ℝ → Vec R} {Z Y W : ℝ → Q} {c : ℝ} {N : ℝ → R}

theorem CompleteShift.carries (hp : CompleteShift X) : Carries X := by
  intro f
  obtain ⟨Y,hY,e⟩ := hp.through 0 (flat f)
  exact ⟨fun t => phi (Y t),by simp only [e,flat_phi],(moves_iff.mp hY).1⟩

theorem Moves.comparison (h : Moves X Y) (k : Moves X W) {x : ℝ → Point} (hx : Traces X x)
    (s : ℝ) : eval (x s) (comparison (Y s) (W s)) = eval (x 0) (comparison (Y 0) (W 0)) := by
  apply advected_at (F:=fun t => Yamabe.comparison (Y t) (W t)) _ hx
  intro t
  simpa only [sub_self,zero_mul,add_zero] using moving_comparison (h t) (k t)

theorem Drifts.product (h : Drifts Z c N X) (hy : Moves X Y) (hw : Moves X W)
    {x : ℝ → Point} (hx : Traces X x) (s : ℝ) :
    eval (x s) (comparison (Y s) (Z s) * comparison (Z s) (W s)) =
      eval (x 0) (comparison (Y 0) (Z 0) * comparison (Z 0) (W 0)) := by
  apply advected_at (F:=fun t => comparison (Y t) (Z t) * comparison (Z t) (W t)) _ hx
  intro t
  have e := (moving_comparison (hy t) (h t)).mul (moving_comparison (h t) (hw t))
  simp only [add_zero] at e
  convert e using 1
  rw [Electric.Chart.dir_mul]
  ring

theorem Drifts.shape (h : Drifts Z c N X) (hp : CompleteShift X) (hy : Moves X Y)
    (h0 : Y 0 = Z 0) (s : ℝ) : Related (Y s) (Z s) := by
  apply related_of_comparison
  intro w
  obtain ⟨W,hw,rfl⟩ := hp.through s w
  apply eval_ext
  intro y
  obtain ⟨x,rfl,hx⟩ := hp.covers s y
  rw [h.product hy hw hx,map_mul,map_mul,hy.comparison hw hx,h0,comparison_self,map_ofNat,map_ofNat]

theorem Drifts.canonical (h : Drifts Z c N X) (hp : CompleteShift X) (hz : Admits (Z 0)) :
    ∃ Y : ℝ → Q, Moves X Y ∧ ∀ t, Admits (Z t) ∧ g (canonical (Z t)) = g (Y t) := by
  obtain ⟨W,hw,h0⟩ := hp.through 0 (Z 0)
  have hW : Admits (W 0) := by rw [h0]; exact hz
  obtain ⟨Y,hy,e⟩ := hw.normalize hp.covers hp.carries hW
  refine ⟨Y,hy,fun t => ⟨(h.shape hp hw h0 t).admits (e t).1,?_⟩⟩
  exact ((h.shape hp hw h0 t).canonical_metric (e t).1).trans (e t).2

#print axioms shear_complete
#print axioms Drifts.product
#print axioms Drifts.shape
#print axioms Drifts.canonical
end ADM.Quantum.Yamabe
