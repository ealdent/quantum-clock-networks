import GowdyCrossChar

/-! # A maximum principle on compact characteristic cones

Only continuity and a directional derivative along each characteristic
are used. The estimate is local in the causal cone and does not require
spatial periodicity or derivatives transverse to the characteristic.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Set Filter
open scoped Topology Interval
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def cone (s t x : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ uIcc s t ∧ |p.2 - x| ≤ |p.1 - t|}

variable {s t x b : ℝ} {p : ℝ × ℝ}

theorem cone_tip (s t x : ℝ) : (t,x) ∈ cone s t x :=
  ⟨right_mem_uIcc,by simp⟩

theorem cone_compact (s t x : ℝ) : IsCompact (cone s t x) := by
  have hc : IsClosed (cone s t x) :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.sub continuous_const).abs
        (continuous_fst.sub continuous_const).abs)
  refine (isCompact_uIcc (a := s) (b := t) |>.prod
    (isCompact_Icc (a := x - |s-t|) (b := x + |s-t|))).of_isClosed_subset hc ?_
  intro p hp
  have hd := abs_sub_right_of_mem_uIcc hp.1
  rw [abs_sub_comm t p.1,abs_sub_comm t s] at hd
  have he : |p.2-x| ≤ |s-t| := hp.2.trans hd
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact ⟨hp.1,by constructor <;> linarith⟩

private theorem distances (hp : p.1 ∈ uIcc s t) (hb : b ∈ uIcc s p.1) :
    |p.1-t| + |b-p.1| = |b-t| := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at hp
    rw [uIcc_of_le hp.1] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hp.2),abs_of_nonpos (sub_nonpos.mpr hb.2),
      abs_of_nonpos (sub_nonpos.mpr (hb.2.trans hp.2))]
    ring
  rw [uIcc_of_ge h] at hp
  rw [uIcc_of_ge hp.2] at hb
  rw [abs_of_nonneg (sub_nonneg.mpr hp.1),abs_of_nonneg (sub_nonneg.mpr hb.1),
    abs_of_nonneg (sub_nonneg.mpr (hp.1.trans hb.1))]
  ring

theorem cone_retreat (hp : p ∈ cone s t x) (hb : b ∈ uIcc s p.1) (a : Bool) :
    (b,p.2 + speed a * (b-p.1)) ∈ cone s t x := by
  refine ⟨uIcc_subset_uIcc_left hp.1 hb,?_⟩
  dsimp only
  rw [add_sub_right_comm,← distances hp.1 hb]
  exact (abs_add_le _ _).trans (add_le_add hp.2 (by rw [abs_mul,abs_speed,one_mul]))

private theorem derivative_sign {f : ℝ → ℝ} {e v : ℝ}
    (hv : v ∈ uIcc s t) (hne : v ≠ s) (hd : HasDerivWithinAt f e (uIcc s t) v)
    (hm : ∀ b ∈ uIcc s v, f b ≤ f v) : 0 ≤ e * (t-s) := by
  rcases le_total s t with h | h
  · have hi : s < v := lt_of_le_of_ne ((uIcc_of_le h ▸ hv : v ∈ Icc s t).1) hne.symm
    have hi' : Ioo s v ⊆ uIcc s v := Ioo_subset_Icc_self.trans Icc_subset_uIcc
    have hd' : HasDerivWithinAt f e (Iio v) v :=
      hd.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hi)
        (hi'.trans (uIcc_subset_uIcc_left hv)))
    refine mul_nonneg ?_ (sub_nonneg.mpr h)
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd') ?_
    filter_upwards [Ioo_mem_nhdsLT hi] with y hy
    rw [slope_comm]
    exact (slope_nonneg_iff_of_le hy.2.le).mpr (hm y (hi' hy))
  have hi : v < s := lt_of_le_of_ne ((uIcc_of_ge h ▸ hv : v ∈ Icc t s).2) hne
  have hi' : Ioo v s ⊆ uIcc s v := Ioo_subset_Icc_self.trans Icc_subset_uIcc'
  have hd' : HasDerivWithinAt f e (Ioi v) v :=
    hd.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hi)
      (hi'.trans (uIcc_subset_uIcc_left hv)))
  refine mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.mpr h)
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd') ?_
  filter_upwards [Ioo_mem_nhdsGT hi] with y hy
  exact (slope_nonpos_iff_of_le hy.1.le).mpr (hm y (hi' hy))

private theorem max_family {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → Field)
    (hc : ∀ a, ContinuousOn (F a) (cone s t x)) :
    ∃ a p, p ∈ cone s t x ∧ ∀ b q, q ∈ cone s t x → F b q ≤ F a p := by
  have h (a : ι) := (cone_compact s t x).exists_isMaxOn ⟨_,cone_tip s t x⟩ (hc a)
  choose y hy hm using h
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => F i (y i))
    Finset.univ_nonempty
  exact ⟨a,y a,hy a,fun b q hq => (hm b hq).trans (ha b (Finset.mem_univ b))⟩

/-- A comparison theorem for a finite collection of null fields. -/
theorem cone_max {ι : Type} [Fintype ι] [Nonempty ι] (sign : ι → Bool)
    {F : ι → Field} {B : ℝ}
    (hc : ∀ a, ContinuousOn (F a) (cone s t x))
    (hd : ∀ a p, p ∈ cone s t x → (∀ b, F b p ≤ F a p) → ∃ e : ℝ, e * (t-s) ≤ 0 ∧
      HasDerivWithinAt (fun b => F a (b,p.2 + speed (sign a) * (b-p.1))) e (uIcc s t) p.1)
    (hi : ∀ a y, |y-x| ≤ |s-t| → F a (s,y) ≤ B) (i : ι) : F i (t,x) ≤ B := by
  by_contra! h
  have hn : t ≠ s := by
    rintro rfl
    exact (hi i x (by simp)).not_gt h
  let δ := (B - F i (t,x)) / (2*(t-s))
  have hz : δ * (t-s) = (B - F i (t,x))/2 := by
    unfold δ
    have he : t-s ≠ 0 := sub_ne_zero.mpr hn
    field_simp
  let G (a : ι) (p : ℝ × ℝ) := F a p + δ * (p.1-s)
  have hg (a) : ContinuousOn (G a) (cone s t x) :=
    (hc a).add (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  obtain ⟨a,p,hp,hm⟩ := max_family G hg
  have hbig : B < G a p := by
    refine lt_of_lt_of_le ?_ (hm i _ (cone_tip s t x))
    simp only [G]
    linarith
  have hne : p.1 ≠ s := by
    intro he
    have h₀ := hi a p.2 (he ▸ hp.2)
    rw [← he,Prod.mk.eta] at h₀
    simp only [G,he,sub_self,mul_zero,add_zero] at hbig
    exact h₀.not_gt hbig
  have hwin (b : ι) : F b p ≤ F a p := (add_le_add_iff_right _).mp (hm b p hp)
  obtain ⟨e,he,he'⟩ := hd a p hp hwin
  have hD : HasDerivWithinAt (fun b => G a (b,p.2 + speed (sign a) * (b-p.1))) (e+δ)
      (uIcc s t) p.1 := by
    simpa only [mul_one] using he'.add
      ((((hasDerivAt_id' p.1).sub_const s).const_mul δ).hasDerivWithinAt)
  have hmax (b) (hb : b ∈ uIcc s p.1) :
      G a (b,p.2+speed (sign a)*(b-p.1)) ≤ G a (p.1,p.2+speed (sign a)*(p.1-p.1)) := by
    rw [sub_self,mul_zero,add_zero,Prod.mk.eta]
    exact hm a _ (cone_retreat hp hb (sign a))
  have hx := derivative_sign hp.1 hne hD hmax
  rw [add_mul,hz] at hx
  linarith

/-- It is enough for the larger component to have nonpositive incoming
derivative oriented from the initial slice s towards the tip t. -/
theorem cone_bound {F : Bool → Field} {B : ℝ}
    (hc : ∀ a, ContinuousOn (F a) (cone s t x))
    (hd : ∀ a p, p ∈ cone s t x → F (!a) p ≤ F a p → ∃ e : ℝ, e * (t-s) ≤ 0 ∧
      HasDerivWithinAt (fun b => F a (b,p.2 + speed a * (b-p.1))) e (uIcc s t) p.1)
    (hi : ∀ a y, |y-x| ≤ |s-t| → F a (s,y) ≤ B) (i : Bool) : F i (t,x) ≤ B := by
  exact cone_max id hc (fun a p hp hm => hd a p hp (hm (!a))) hi i

#print axioms cone
#print axioms cone_tip
#print axioms cone_compact
#print axioms cone_retreat
#print axioms cone_max
#print axioms cone_bound
end ADM.Gowdy.Cross.Char
