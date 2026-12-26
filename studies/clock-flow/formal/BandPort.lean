import ClockFlow.Excitation

/-! Bound and forced moments from the physical operator alone.
An auxiliary circle spectrum need not be assumed. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Module Prediction Backward Sustained Filter Topology
variable {Y ι : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} (H : Band Y q)

namespace Band

theorem wave (x : Y) (h : H.P x = 0) (n : ℕ) :
    ‖op H.T.toLinearMap n x‖ ≤ ‖x‖ := by
  let L := H.lift (fun _ : Unit => x)
  have e : L.L (L.v ()) = x := by
    change H.Q x = _
    rw [Q_def,h,sub_zero]
  rw [apply_op]
  change ‖Distance.act L.T n x‖ ≤ _
  rw [← e,← L.read]
  apply (L.norm _).trans
  rw [LinearIsometryEquiv.norm_map,e]
  exact (pair_norm x).le

theorem back (e : ι → Y) (h : ∀ i, H.P (e i) = 0) (i : ι) :
    (H.lift e).L ((H.lift e).v i) = e i := by
  change H.Q (e i) = _
  rw [Q_def,h,sub_zero]

theorem overlap (e : ι → Y) (h : ∀ i, H.P (e i) = 0) (i : ι) (z : Double Y) :
    inner ℝ ((H.lift e).v i) z = inner ℝ (e i) ((H.lift e).L z) := by
  change inner ℝ (pair (e i) 0) z = inner ℝ (e i) (H.Q (z 0))
  rw [dot,fst,snd,inner_zero_left,add_zero,← H.Q_orth,Q_def,h,sub_zero]

theorem force (e : ι → Y) (h : ∀ i, H.P (e i) = 0)
    (D : Lift.Detectors (H.lift e) q) (i : ι) {f : ℕ → ℕ} (u : Tendsto f atTop atTop)
    (v : Tendsto (fun j => ‖D.B (f j) (D.g i)‖^2 / (q^(f j))^2) atTop (𝓝 (2*‖e i‖^2)))
    (j : ι) (m : ℕ) :
    inner ℝ (e i) (op H.T.toLinearMap m (e j)) = q^m*inner ℝ (e i) (e j) := by
  have l : ∀ r < 2*‖(H.lift e).v i‖^2,
      ∃ᶠ n in atTop, r < ‖D.B n (D.g i)‖^2 / (q^n)^2 := by
    change ∀ r < 2*‖pair (e i) 0‖^2, _
    rw [pair_norm]
    intro r z
    apply u.frequently
    exact (v.eventually (lt_mem_nhds z)).frequently
  have w := Lift.forced H.pos H.small D i l j m
  rw [H.overlap e h,H.overlap e h,Lift.read,H.back e h] at w
  rw [apply_op]
  exact w

end Band
end ClockFlow.Persistent
