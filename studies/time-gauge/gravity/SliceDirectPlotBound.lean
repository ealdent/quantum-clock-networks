import SliceDirectPlotBoundSection
import SliceDirectPlotBoundBaire

/-! Operator-norm regularity forced by images of constant sections. -/
noncomputable section
namespace ADM.Slice.Direct
open scoped Topology NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : P → Surface} {p : P}

/-- Acting on constant sections alone forces local operator-norm Lipschitz
regularity along any admissible smooth plot. -/
theorem plot_lipschitz (A : Surface → Pair.Op Shift.H)
    (ha : ∀ ψ : Shift.H, (fun R => A R ψ) ∈ full b S)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, LipschitzOnWith K (A ∘ Y) V :=
  uniform_plot_bound (A ∘ Y) fun ψ =>
    section_plot_bound (b := b) (S := S) ⟨_,ha ψ⟩ hy hg

theorem plot_continuous (A : Surface → Pair.Op Shift.H)
    (ha : ∀ ψ : Shift.H, (fun R => A R ψ) ∈ full b S)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) :
    ContinuousAt (A ∘ Y) p := by
  obtain ⟨_,_,hV,hl⟩ := plot_lipschitz A ha hy hg
  exact hl.continuousOn.continuousAt hV

theorem line_continuous (A : Surface → Pair.Op Shift.H)
    (ha : ∀ ψ : Shift.H, (fun R => A R ψ) ∈ full b S)
    {R d : Surface} (hg : Good b.patch S R) (hd : Regular S V d) :
    ContinuousAt (fun t => A (line R d t)) (0 : ℝ) :=
  plot_continuous A ha (Plot.line hg.regular hd 0) (by simpa using hg)

#print axioms plot_lipschitz
#print axioms plot_continuous
#print axioms line_continuous

end ADM.Slice.Direct
