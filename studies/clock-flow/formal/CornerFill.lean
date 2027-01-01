import ClockFlow.TubeTile

/-! A timelike corner can be rounded using finitely many straight
segments. Rectangles meeting only at a point are insufficient. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}
variable {u v r i j : ℝ} {P : ℝ → ℝ → Prop}

theorem linear (u : a ≤ x) (p : i ∈ Icc (0:ℝ) 1) :
    a+(x-a)*i ∈ Icc a x := by
  constructor <;> nlinarith [p.1,p.2]

theorem grow (m : Span P) (d : a ≤ u) (g : u < x) (e : b < y)
    (w : (u-a)/(x-a) < r)
    (l : Solid P a b u (b+(y-b)*r)) (h : Solid P u b x y) : Solid P a b x y := by
  have f := d.trans_lt g
  refine m a b x y f e ⟨_,sub_pos.mpr w,?_⟩
  intro i s j t k
  have z := linear f.le s
  have p := linear e.le t
  rcases le_total (a+(x-a)*i) u with v|v
  · have q : i ≤ (u-a)/(x-a) := by rw [le_div_iff₀ (sub_pos.mpr f)]; linarith
    have j' : j < r := by linarith [(abs_lt.mp k).2]
    exact l _ ⟨z.1,v⟩ _ ⟨p.1,by nlinarith⟩
  exact h _ ⟨v,z.2⟩ _ p

theorem fill (m : Span P) (d : a ≤ u) (g : u < x) (e : b < v)
    (l : Solid P a b u v) (h : Solid P u b x y) : Solid P a b x y := by
  have f := d.trans_lt g
  obtain ⟨r,w,small⟩ := exists_between ((div_lt_one (sub_pos.mpr f)).mpr
    (sub_lt_sub_right g a))
  have nr : 0 < r := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr d) (sub_pos.mpr f).le) w
  have t : Tendsto (fun n : ℕ => (y-b)*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nr.le small).const_mul (y-b)
  obtain ⟨n,k⟩ := (t.eventually (gt_mem_nhds (sub_pos.mpr e))).exists
  have step (n : ℕ) (j : ℝ) (z : j ≤ y) (k : (j-b)*r^n < v-b) : Solid P a b x j := by
    induction n generalizing j with
    | zero =>
      rw [pow_zero,mul_one] at k
      intro s hs t ht
      rcases le_total s u with p|p
      · exact l _ ⟨hs.1,p⟩ t ⟨ht.1,by linarith [ht.2]⟩
      exact h _ ⟨p,hs.2⟩ t ⟨ht.1,ht.2.trans z⟩
    | succ n ih =>
      rcases lt_or_ge b j with p|p
      · have q := ih (b+(j-b)*r) (by nlinarith) (by rw [pow_succ] at k; linarith)
        exact grow m d g p w (fun s hs => q _ ⟨hs.1,hs.2.trans g.le⟩)
          (fun s hs t ht => h s hs t ⟨ht.1,ht.2.trans z⟩)
      intro s hs t ht
      rcases le_total s u with f|f
      · exact l _ ⟨hs.1,f⟩ t ⟨ht.1,by linarith [ht.2]⟩
      exact h _ ⟨f,hs.2⟩ t ⟨ht.1,ht.2.trans z⟩
  exact step n y le_rfl k

end ClockFlow.Tube
