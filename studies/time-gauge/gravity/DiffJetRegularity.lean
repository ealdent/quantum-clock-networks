import DiffJetTables

/-! # Classical regularity of the chart and its correction -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {s : S}
  {k n : ℕ} {r : WithTop ℕ∞} {x : E}

variable [CompleteSpace E] {f : E → F} {g : F → G}

theorem smooth_localTerm (hf : ContDiffAt ℝ (r+n) f x) (hi : (fderiv ℝ f x).IsInvertible)
    (hk : 1 ≤ k) (lo : k ≤ n) : ContDiffAt ℝ r (localTerm k n f) x := by
  have a : ContDiffAt ℝ n f x := hf.of_le (le_add_self)
  have h := (analytic_chartTable a hi (hk.trans lo) k).of_le (show r ≤ ω from le_top)
  have d := h.comp₂ (f₁ := id) contDiffAt_id (smooth_jets hf)
  apply d.congr_of_eventuallyEq
  filter_upwards [a.eventually (by simp)] with y hy
  exact chart_factor hy hk lo

/-- The extension of the difference to inputs with only k+r derivatives is C^r
as a function of the spatial point. No derivatives at order n of f are needed. -/
theorem smooth_displacement (hf : ContDiffAt ℝ (r+k) f x)
    (hg : ContDiffAt ℝ (r+n) g (f x)) (hi : (fderiv ℝ f x).IsInvertible)
    (hj : (fderiv ℝ g (f x)).IsInvertible) (hk : 1 ≤ k) (lo : k ≤ n) :
    ContDiffAt ℝ r (displacement k n f g) x := by
  have a : ContDiffAt ℝ k f x := hf.of_le le_add_self
  have b : ContDiffAt ℝ n g (f x) := hg.of_le le_add_self
  have e := (analytic_shiftTable a b hi hj hk lo).of_le (show r ≤ ω from le_top)
  have d := e.comp₂ (f₁ := id) (f₂ := fun y => (jets k f y,jets n g (f y))) contDiffAt_id
    ((smooth_jets hf).prodMk ((smooth_jets hg).comp _ (hf.of_le le_self_add)))
  apply d.congr_of_eventuallyEq
  filter_upwards [a.eventually (by simp),hf.continuousAt.eventually (b.eventually (by simp))]
    with y hy hy'
  exact shift_factor hy hy' hk lo

/-- At orders k through 2k this also applies to the original coordinate difference.
Here both constituent terms are defined on a neighborhood with n derivatives. -/
theorem smooth_change (hf : ContDiffAt ℝ (r+k) f x) (hg : ContDiffAt ℝ (r+n) g (f x))
    (hi : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).IsInvertible ∧ (fderiv ℝ g (f y)).IsInvertible)
    (hk : 1 ≤ k) (lo : k ≤ n) (le : n ≤ 2*k) (en : (n : WithTop ℕ∞) ≤ r + k) :
    ContDiffAt ℝ r (fun y => localTerm k n (g ∘ f) y - localTerm k n f y) x := by
  have a : ContDiffAt ℝ n f x := hf.of_le en
  have b : ContDiffAt ℝ n g (f x) := hg.of_le le_add_self
  obtain ⟨i,j⟩ := hi.self_of_nhds
  apply (smooth_displacement hf hg i j hk lo).congr_of_eventuallyEq
  filter_upwards [a.eventually (by simp),hf.continuousAt.eventually (b.eventually (by simp)),hi]
    with y hy hy' h
  exact displacement_eq hy hy' h.1 h.2 hk lo le

#print axioms smooth_localTerm
#print axioms smooth_displacement
#print axioms smooth_change
end ADM.DiffJet
