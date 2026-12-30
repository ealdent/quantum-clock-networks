import ModularTime.Cluster

/-! A continuous path covered by countably many closed totally
disconnected sets is constant. Work on the closed set of parameters
where the path is not locally constant. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

def locus (f : ℝ → X) := (⋃ x, interior (f ⁻¹' {x}))ᶜ

omit [MetricSpace X] in
theorem interior_of_misses (f : ℝ → X) (s : Set ℝ) (x : X)
    (h : ∀ t ∈ locus f ∩ s, f t ≠ x) :
    s ⊆ (f ⁻¹' {x})ᶜ ∪ interior (f ⁻¹' {x}) := by
  intro t u
  by_cases a : t ∈ f ⁻¹' {x}
  · have b : t ∉ locus f := fun k => h t ⟨k,u⟩ a
    obtain ⟨y,m⟩ := mem_iUnion.mp (not_not.mp b)
    have r : f t = y := (show t ∈ f ⁻¹' {y} from interior_subset m)
    have l : y = x := r.symm.trans a
    exact Or.inr (l ▸ m)
  exact Or.inl a

theorem misses (p : Continuous f) {s : Set ℝ} (c : IsPreconnected s) (x : X)
    (h : ∀ t ∈ locus f ∩ s, f t ≠ x) (t : ℝ) (ts : t ∈ s) (e : f t ≠ x) :
    ∀ u ∈ s, f u ≠ x := by
  have a : IsOpen (f ⁻¹' {x})ᶜ := (isClosed_singleton.preimage p).isOpen_compl
  exact fun _ hu => c.subset_left_of_subset_union a isOpen_interior
    (disjoint_compl_left.mono_right interior_subset)
    (interior_of_misses f s x h) ⟨t,ts,e⟩ hu

variable {ι : Type*} [Countable ι]

theorem restricted_cover {D : Set ℝ} (d : IsClosed D) (k : D.Nonempty)
    {Y : ι → Set ℝ} (closed : ∀ n, IsClosed (Y n)) (cover : ∀ t, ∃ n, t ∈ Y n) :
    ∃ n a b, (D ∩ Ioo a b).Nonempty ∧ D ∩ Ioo a b ⊆ Y n := by
  haveI : IsClosed D := d
  haveI : Nonempty D := k.to_subtype
  let V := fun n => (Subtype.val : D → ℝ) ⁻¹' Y n
  have all : ⋃ n, V n = univ := eq_univ_of_forall fun t => mem_iUnion.mpr (cover t)
  obtain ⟨n,t,m⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (closed n).preimage (continuous_subtype_val (p := (· ∈ D)))) all
  obtain ⟨W,p,w⟩ := isOpen_induced_iff.mp (isOpen_interior (s := V n))
  have tw : (t:ℝ) ∈ W := by change t ∈ Subtype.val ⁻¹' W; rwa [w]
  obtain ⟨a,b,g,l⟩ := mem_nhds_iff_exists_Ioo_subset.mp (p.mem_nhds tw)
  refine ⟨n,a,b,⟨_,t.property,g⟩,?_⟩
  rintro x ⟨hx,y⟩
  have u : (⟨x,hx⟩ : D) ∈ interior (V n) := by rw [← w]; exact l y
  exact (show (⟨x,hx⟩ : D) ∈ V n from interior_subset u)

theorem thin (p : Continuous f) (Y : ι → Set X) (closed : ∀ n, IsClosed (Y n))
    (cover : ∀ t, ∃ n, f t ∈ Y n)
    (small : ∀ n, ∀ s, s ⊆ Y n → IsPreconnected s → s.Subsingleton) :
    ∀ t, f t = f 0 := by
  have loop : ¬ (locus f).Nonempty := by
    intro e
    have d : IsClosed (locus f) := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
    obtain ⟨n,a,b,⟨t,dt,it⟩,loc⟩ :=
      restricted_cover d e (Y := fun n => f ⁻¹' Y n) (fun n => (closed n).preimage p) cover
    have all : f '' Ioo a b ⊆ Y n := by
      rintro _ ⟨s,h,rfl⟩
      by_contra m
      have j : ∀ v ∈ locus f ∩ Ioo a b, f v ≠ f s :=
        fun v hv eq => m (eq ▸ (show f v ∈ Y n from loc hv))
      exact misses p isPreconnected_Ioo (f s) j t it (j t ⟨dt,it⟩) s h rfl
    have w := small n _ all (isPreconnected_Ioo.image _ p.continuousOn)
    apply dt
    refine mem_iUnion.mpr ⟨f t,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds it) fun x hx =>
      w (mem_image_of_mem f hx) (mem_image_of_mem f it)
  intro t
  by_contra q
  exact misses p isPreconnected_univ (f 0) (fun x hx => (loop ⟨x,hx.1⟩).elim)
    t (mem_univ _) q 0 (mem_univ _) rfl

end
end ModularTime.Ruler
