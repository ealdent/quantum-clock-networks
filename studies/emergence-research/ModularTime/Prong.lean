import ModularTime.ShortPaths

namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X} {d : ℝ}

theorem whole_between (p : Dial f)
    (sep : ∀ s t, |s-t| ≤ 2*d → f s = f t → s = t)
    {x a b : ℝ} {Y : Set X} (c : IsPreconnected Y)
    (cov : Y ⊆ f '' Icc (x-d) (x+d)) (ha : a ∈ Icc (x-d) (x+d))
    (hb : b ∈ Icc (x-d) (x+d)) (u : f a ∈ Y) (v : f b ∈ Y) :
    ∀ z ∈ Icc a b, f z ∈ Y := by
  rintro z ⟨az,zb⟩
  let U := f '' Icc (x-d) z
  let V := f '' Icc z (x+d)
  have cover : Y ⊆ U ∪ V := by
    intro y h
    obtain ⟨t,⟨l,r⟩,rfl⟩ := cov h
    rcases le_total t z with e|e
    · exact Or.inl ⟨t,⟨l,e⟩,rfl⟩
    exact Or.inr ⟨t,⟨e,r⟩,rfl⟩
  obtain ⟨_,hy,⟨s,⟨l,m⟩,rfl⟩,⟨t,⟨n,r⟩,e⟩⟩ := isPreconnected_closed_iff.mp c U V
    (isCompact_Icc.image p.cont).isClosed (isCompact_Icc.image p.cont).isClosed cover
    ⟨_,u,a,⟨ha.1,az⟩,rfl⟩ ⟨_,v,b,⟨zb,hb.2⟩,rfl⟩
  have same := sep t s (abs_le.mpr ⟨by linarith,by linarith⟩) e
  rwa [show z = s by linarith]

/-- An arc from the centre, extended constantly outside [0,1], suffices.
Retracing within a branch is harmless if it avoids the centre. -/
structure Prong (f : ℝ → X) (x : ℝ) (g : ℝ → X) : Prop where
  cont : Continuous g
  inside : range g ⊆ range f
  start : f x = g 0
  leaves : ∀ b : ℝ, 0 < b → b ≤ 1 → g b ≠ f x

theorem Prong.side (p : Dial f) (pos : 0 < d)
    (sep : ∀ s t, |s-t| ≤ 2*d → f s = f t → s = t) {x : ℝ}
    (u : Prong f x g) :
    ∃ t ∈ Icc (x-d) (x+d), t ≠ x ∧
      (∀ z ∈ Icc x t, f z ∈ g '' Icc 0 1) ∧
      (∀ z ∈ Icc t x, f z ∈ g '' Icc 0 1) := by
  obtain ⟨b,l,r,h⟩ := local_path p pos sep u.cont u.inside u.start
  let Y := g '' Icc 0 b
  have m : g b ∈ Y := ⟨b,⟨l.le,le_rfl⟩,rfl⟩
  obtain ⟨t,e,w⟩ := h m
  have c : IsPreconnected Y := isPreconnected_Icc.image _ u.cont.continuousOn
  have s : f x ∈ Y := ⟨0,⟨le_rfl,l.le⟩,u.start.symm⟩
  have j : x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  have z : f t ∈ Y := w.symm ▸ m
  have grow : Y ⊆ g '' Icc 0 1 := image_mono (Icc_subset_Icc le_rfl r)
  exact ⟨t,e,fun k => u.leaves b l r (w.symm.trans (congrArg f k)),
    fun a ha => grow (whole_between p sep c h j e s z a ha),
    fun a ha => grow (whole_between p sep c h e j z s a ha)⟩
end
end ModularTime.Ruler
