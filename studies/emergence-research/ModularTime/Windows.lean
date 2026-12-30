import ModularTime.UnfoldArc

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

/-- Every point of this map is inside a simple compact arc,
uniformly separated in the original metric from its endpoints. -/
structure Windows (f : ℝ → X) : Prop where
  cont : Continuous f
  size : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, ∃ a b, t ∈ Ioo a b ∧ InjOn f (Icc a b) ∧
    d ≤ dist (f t) (f a) ∧ d ≤ dist (f t) (f b)

theorem Windows.locally (h : Windows f) : IsLocallyInjective f := by
  obtain ⟨_,_,v⟩ := h.size
  intro t
  obtain ⟨a,b,m,i,_,_⟩ := v t
  exact ⟨Ioo a b,isOpen_Ioo,m,i.mono Ioo_subset_Icc_self⟩

theorem core (c : ContinuousOn f (Icc (-1) 1)) (i : InjOn f (Icc (-1) 1)) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc (-(1/2:ℝ)) (1/2),
      d ≤ dist (f s) (f (-1)) ∧ d ≤ dist (f s) (f 1) := by
  let S := Icc (-(1/2:ℝ)) (1/2)
  have sub : S ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  let F := fun s => min (dist (f s) (f (-1))) (dist (f s) (f 1))
  have k : ContinuousOn F S := by
    have d := c.mono sub
    exact continuous_min.comp_continuousOn ((continuous_dist.comp_continuousOn
      (d.prodMk (continuousOn_const (c := f (-1))))).prodMk
        (continuous_dist.comp_continuousOn (d.prodMk (continuousOn_const (c := f 1)))))
  obtain ⟨s,m,h⟩ := isCompact_Icc.exists_isMinOn ⟨(0:ℝ),by norm_num [S]⟩ k
  have l : 0 < F s := lt_min
    (dist_pos.mpr fun e => (show s ≠ -1 by linarith [m.1]) (i (sub m) (by simp) e))
    (dist_pos.mpr fun e => (show s ≠ 1 by linarith [m.2]) (i (sub m) (by simp) e))
  exact ⟨F s,l,fun _ hx => le_min_iff.mp (h hx)⟩

theorem nearest (t : ℝ) :
    ∃ n : ℤ, t-n ∈ Icc (-(1/2:ℝ)) (1/2) := by
  exact ⟨⌊t+1/2⌋,by constructor <;>
    linarith [Int.floor_le (t+1/2),Int.lt_floor_add_one (t+1/2)]⟩

theorem Adjacent.windows (p : Homogeneous H) (m : u ∈ H) (e : Adjacent f u) :
    Windows (repeatArc f u) := by
  let π := repeatArc f u
  have eq (n : ℤ) (x : ℝ) : π x = (u ^ n) (π (x-n)) := by
    simpa only [add_sub_cancel] using repeat_translate f u n (x-n)
  have image (n : ℤ) (x : ℝ) (h : x ∈ Icc ((n:ℝ)-1) (n+1)) :
      x-n ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have inside (n : ℤ) (t : ℝ) (h : t-n ∈ Icc (-(1/2:ℝ)) (1/2)) :
      t ∈ Ioo ((n:ℝ)-1) (n+1) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have k := e.centre m p
  constructor
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨n,h⟩ := nearest t
    have c := (p.isom _ (H.zpow_mem m n)).continuous.comp_continuousOn
      (k.comp (continuous_id.sub continuous_const).continuousOn
        (show MapsTo (fun x : ℝ => x-n) (Icc ((n:ℝ)-1) (n+1)) (Icc (-1) 1)
          from fun x hx => image n x hx))
    exact (c.congr (show EqOn π _ (Icc ((n:ℝ)-1) (n+1)) from fun x _ => eq n x)).continuousAt
      (Icc_mem_nhds (inside n t h).1 (inside n t h).2)
  obtain ⟨d,l,q⟩ := core k e.two
  refine ⟨d,l,fun t => ?_⟩
  obtain ⟨n,h⟩ := nearest t
  refine ⟨_,_,inside n t h,?_,?_⟩
  · intro a ha b hb w
    change π a = π b at w
    rw [eq n a,eq n b] at w
    exact sub_left_inj.mp (e.two (image n a ha) (image n b hb)
      ((u ^ n).injective w))
  have z (a : ℝ) : dist (π t) (π (n+a)) = dist (π (t-n)) (π a) := by
    rw [eq n t,show π (n+a) = (u ^ n) (π a) from repeat_translate f u n a,
      (p.isom _ (H.zpow_mem m n)).dist_eq]
  change d ≤ dist (π t) (π (n-1)) ∧ d ≤ dist (π t) (π (n+1))
  rw [sub_eq_add_neg,z,z]
  exact q _ h
end
end ModularTime.Epoch
