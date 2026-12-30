import ModularTime.Prong

namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X} {d : ℝ}

/-- The two initial paths only have their starting point in common. -/
def Separate (g h : ℝ → X) (z : X) : Prop :=
  ∀ y ∈ g '' Icc 0 1, y ∈ h '' Icc 0 1 → y = z

/-- Three continuous branches at a common centre always meet again in
at least one pair. This includes dense recurrent and periodic dials. -/
theorem no_triod (p : Dial f) {x : ℝ} {a b c : ℝ → X}
    (ha : Prong f x a) (hb : Prong f x b) (hc : Prong f x c)
    (ab : Separate a b (f x)) (ac : Separate a c (f x))
    (bc : Separate b c (f x)) : False := by
  obtain ⟨e,l,k⟩ := p.gap
  let d := e/2
  have pos : 0 < d := by unfold d; positivity
  have sep : ∀ s t, |s-t| ≤ 2*d → f s = f t → s = t :=
    fun s t h => k s t (h.trans (by unfold d;linarith))
  let S := fun (z : ℝ) (u : ℝ → X) =>
    z ∈ Icc (x-d) (x+d) ∧ z ≠ x ∧
      (∀ w ∈ Icc x z, f w ∈ u '' Icc 0 1) ∧ (∀ w ∈ Icc z x, f w ∈ u '' Icc 0 1)
  have unlike {s t : ℝ} {u v : ℝ → X} (hs : S s u) (ht : S t v)
      (dis : Separate u v (f x)) : (s < x ↔ ¬ t < x) := by
    obtain ⟨⟨sl,sr⟩,sn,sa,sb⟩ := hs
    obtain ⟨⟨tl,tr⟩,tn,ta,tb⟩ := ht
    constructor
    · intro si ti
      have z := dis _ (sb (max s t) ⟨le_max_left _ _,(max_lt si ti).le⟩)
        (tb _ ⟨le_max_right _ _,(max_lt si ti).le⟩)
      apply (max_lt si ti).ne
      exact sep _ _ (abs_le.mpr ⟨by linarith [le_max_left s t],
        by linarith [max_lt si ti]⟩) z
    intro j
    by_contra w
    have si := lt_of_le_of_ne (le_of_not_gt w) sn.symm
    have ti := lt_of_le_of_ne (le_of_not_gt j) tn.symm
    have z := dis _ (sa (min s t) ⟨(lt_min si ti).le,min_le_left _ _⟩)
      (ta _ ⟨(lt_min si ti).le,min_le_right _ _⟩)
    apply (lt_min si ti).ne'
    exact sep _ _ (abs_le.mpr ⟨by linarith [lt_min si ti],
      by linarith [min_le_left s t]⟩) z
  obtain ⟨s,hs⟩ : ∃ s, S s a := ha.side p pos sep
  obtain ⟨t,ht⟩ : ∃ t, S t b := hb.side p pos sep
  obtain ⟨u,hu⟩ : ∃ u, S u c := hc.side p pos sep
  have v := unlike hs ht ab
  have w := unlike hs hu ac
  have y := unlike ht hu bc
  have inner := (w.trans y.symm).symm.trans v
  have n : ¬ t < x := fun q => (inner.mp q) q
  exact n (inner.mpr n)
end
end ModularTime.Ruler
