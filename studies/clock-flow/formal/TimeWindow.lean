import ClockFlow.NullRead

/-! Half-tube classification. A horizon on the second axis yields
precisely a wedge; when both coordinates grow unboundedly the algebra
is all bounded operators. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}


structure Track (L B R H : ℝ → ℝ) : Prop where
  sweep : Sweep L B R H
  run : ∀ x, ∃ t, 0 ≤ t ∧ x ≤ R t

def windows (M : ℝ → ℝ → Set A) (L B R H : ℝ → ℝ) :=
  {z | ∃ t, 0 ≤ t ∧ z ∈ room M (L t) (B t) (R t) (H t)}

variable {L B R H : ℝ → ℝ}

theorem view (p : Detect M) (o : Order M) (t : Track L B R H) (m : 0 ≤ x) :
    SweepView M (windows M L B R H) (L 0) (B 0) (R x) (H x) := by
  let T := Icc (0:ℝ) x
  haveI : PreconnectedSpace ↥T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have f : Sweep (fun i : ↥T => L i) (fun i => B i) (fun i => R i) (fun i => H i) :=
    ⟨t.sweep.startX.comp continuous_subtype_val,t.sweep.startY.comp continuous_subtype_val,
      t.sweep.endX.comp continuous_subtype_val,t.sweep.endY.comp continuous_subtype_val,
      fun _ => t.sweep.ax _,fun _ => t.sweep.by' _,
      fun _ _ g => t.sweep.ma g,fun _ _ g => t.sweep.mb g,
      fun _ _ g => t.sweep.mx g,fun _ _ g => t.sweep.my g⟩
  apply aperture p o f _ ⟨0,le_rfl,m⟩ (fun i => i.prop.1) ⟨x,m,le_rfl⟩
  intro i z u
  exact subset_centralizer_centralizer (show z ∈ windows M L B R H from ⟨i,i.prop.1,u⟩)

theorem cover_box (p : Detect M) (o : Order M) (t : Track L B R H)
    (v : ∃ s, 0 ≤ s ∧ y ≤ H s) (x : ℝ) :
    SweepView M (windows M L B R H) (L 0) (B 0) x y := by
  obtain ⟨s,k,j⟩ := v
  obtain ⟨u,h,f⟩ := t.run x
  exact (view p o t (k.trans (le_max_left s u))).reduce
    (f.trans (t.sweep.mx (le_max_right _ _))) (j.trans (t.sweep.my (le_max_left _ _)))

theorem unhindered (p : Detect M) (o : Order M) (e : Edges M)
    (t : Track L B R H) (v : ∀ y, ∃ s, 0 ≤ s ∧ y ≤ H s)
    (f : alg (M (L 0) (-(B 0)))=M (L 0) (-(B 0)))
    (k : M (L 0) (-(B 0)) ∩ (M (L 0) (-(B 0))).centralizer ⊆ (univ : Set A).centralizer) :
    alg (windows M L B R H)=univ :=
  complete k f e (fun x y _ _ => cover_box p o t (v y) x)

theorem horizon (p : Detect M) (o : Order M) (e : Edges M)
    (t : Track L B R H) (v : ∀ y, y < d → ∃ s, 0 ≤ s ∧ y ≤ H s)
    (stop : ∀ s, 0 ≤ s → H s ≤ d)
    (c : IsClosed {y | M (L 0) (-y) ⊆ alg (windows M L B R H)})
    (f : alg (M (L 0) (-d))=M (L 0) (-d)) :
    alg (windows M L B R H)=M (L 0) (-d) := by
  apply Subset.antisymm
  · apply under _ f
    rintro z ⟨s,h,b⟩
    exact (o _ _ _ _).mpr ⟨t.sweep.ma h,neg_le_neg (stop _ h)⟩ b.1
  have g : Ioo (B 0) d ⊆ {y | M (L 0) (-y) ⊆ alg (windows M L B R H)} := by
    intro y b
    apply e.right
    intro x h
    exact (cover_box p o t (v y b.2) x).across e ⟨b.1.le,le_rfl⟩ h
  have l := closure_minimal g c
  rw [closure_Ioo ((t.sweep.by' 0).trans_le (stop 0 le_rfl)).ne] at l
  exact l ⟨(t.sweep.by' 0).le.trans (stop 0 le_rfl),le_rfl⟩

end ClockFlow.Lab
