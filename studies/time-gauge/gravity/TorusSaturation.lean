import TorusSaturationLimit
import TorusSaturationDirections
import TorusClipSymbol

/-! # Saturation along one all-mode phase assignment -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Saturation
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem profile_limit (ha : 0 < a) (Q P : Site → ℝ) (e : Site → Plane)
    (hq : ∀ i, (Q i)^2 = 1) (hp : ∀ i, (P i)^2 = 1) (he : ∀ i, sqLength (e i) = 1)
    (r : ℝ) :
    Tendsto (fun w : ℝ × Labels => weaken (data b ρ ha b.unit r (w.1 • w.2)))
      (atTop ×ˢ 𝓝 (direction Q P e)) (𝓝 (weaken (profile ha Q P e r))) := by
  have hQ : Continuous (rawQ b ρ b.unit) :=
    (rawQ_cont b ρ).comp (continuous_const.prodMk continuous_id)
  have hP : Continuous (rawP b ρ b.unit) :=
    (rawP_cont b ρ).comp (continuous_const.prodMk continuous_id)
  have q := slot_limit ha _ hQ (direction Q P e) (scale_Q b ρ) Q e hq he
    (position_pos Q P e b ρ) (position_dir Q P e b ρ)
  have p := slot_limit ha _ hP (direction Q P e) (scale_P b ρ) P e hp he
    (momentum_pos Q P e b ρ) (momentum_dir Q P e b ρ)
  have hr : |r-r| ≤ a := by simpa using ha.le
  refine of_entries (s:=r) (a:=a) (fun w => mem_compactSet (data_mem b ρ ha hr _ _))
    (mem_compactSet (profile_mem ha Q P e hr)) ?_
  exact (tendsto_const_nhds (x:=r)).prodMk_nhds (q.prodMk_nhds p)

theorem saturates (ha : Window u a) (Q P : Site → ℝ) (e : Site → Plane)
    (hq : ∀ i, (Q i)^2 = 1) (hp : ∀ i, (P i)^2 = 1) (he : ∀ i, sqLength (e i) = 1) :
    ∃ z : Labels, (∀ i, ‖z i‖ = 1) ∧ ∀ r : ℝ, |r-s| ≤ a →
      Tendsto (fun w : ℝ × Labels => weaken (data b ρ ha.pos b.unit r (w.1 • w.2)))
        (atTop ×ˢ 𝓝 z) (𝓝 (weaken (profile ha.pos Q P e r))) :=
  ⟨direction Q P e,unit Q P e hq hp he,fun r _ => profile_limit b ρ ha.pos Q P e hq hp he r⟩

/-- The scale component cancels from the state difference. -/
theorem uniform_state (ha : 0 < a) (Q P : Site → ℝ) (e : Site → Plane)
    (hq : ∀ i, (Q i)^2 = 1) (hp : ∀ i, (P i)^2 = 1) (he : ∀ i, sqLength (e i) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℝ × Labels in atTop ×ˢ 𝓝 (direction Q P e), ∀ r : ℝ,
      dist (weaken (data b ρ ha b.unit r (w.1 • w.2))) (weaken (profile ha Q P e r)) < ε := by
  filter_upwards [Metric.tendsto_nhds.mp (profile_limit b ρ ha Q P e hq hp he 0) ε hε]
    with w hw r
  have hr : data b ρ ha b.unit r (w.1 • w.2) - profile ha Q P e r =
      data b ρ ha b.unit 0 (w.1 • w.2) - profile ha Q P e 0 := by
    exact Prod.ext ((sub_self _).trans (sub_self _).symm) rfl
  rw [dist_eq_norm,← map_sub,hr,map_sub,← dist_eq_norm]
  exact hw

theorem uniform_symbol (ha : Window u a) (Q P : Site → ℝ) (e : Site → Plane)
    (hq : ∀ i, (Q i)^2 = 1) (hp : ∀ i, (P i)^2 = 1) (he : ∀ i, sqLength (e i) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℝ × Labels in atTop ×ˢ 𝓝 (direction Q P e), ∀ r : ℝ, |r-s| ≤ a →
      |symbol b ρ ha b.unit r (w.1 • w.2) - u.H (profile ha.pos Q P e r)| < ε := by
  obtain ⟨δ,hδ,hu⟩ := (Metric.uniformContinuousOn_iff.mp
    ((compact s a).uniformContinuousOn_of_continuous ha.cont)) ε hε
  filter_upwards [uniform_state b ρ ha.pos Q P e hq hp he δ hδ] with w hw r hr
  rw [← Real.dist_eq]
  exact hu _ (mem_compactSet (data_mem b ρ ha.pos hr _ _))
    _ (mem_compactSet (profile_mem ha.pos Q P e hr)) (hw r)

#print axioms profile_limit
#print axioms saturates
#print axioms uniform_state
#print axioms uniform_symbol

end ADM.Quantum.TorusAtlas.Clip.Saturation
