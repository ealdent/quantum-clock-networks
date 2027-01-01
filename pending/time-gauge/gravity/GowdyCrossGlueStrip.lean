import GowdyCrossGlueBase

/-! # Continuation on an arbitrary compact positive strip

Keep one lifespan throughout the construction. The a priori bound at
each new endpoint uses the original slice and the same lower bound on
time. Only the passage to global solutions needs uniqueness.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {l r a b s B δ : ℝ} {u : Bundle} {f : Profile}

private theorem slice_estimate (est : Estimate) (hl : 0 < l) (ha : l ≤ a)
    (hu : Solves u a b) (hs : s ∈ Icc a b) (he : Starts u s f)
    (hB : 0 ≤ B) (hf : ∀ i x, |f i x| ≤ B) (t : ℝ) (ht : t ∈ Icc a b) :
    ∀ i x, |slice u t i x| ≤ 2 * (s/l) * B := by
  intro i x
  have hh : ∀ j y, |u j (s,y)| ≤ B := fun j y => by rw [he j y]; exact hf j y
  refine (est hu (hl.trans_le ha) hs hB hh i t x ht).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (hl.le.trans (ha.trans hs.1)) hl ha)
    (by norm_num)) hB

/-- Extend by up to one lifespan on each side, including degenerate sides. -/
private theorem extend_both (est : Estimate) (hl : 0 < l) (hB : 0 ≤ B)
    (hf : ∀ i x, |f i x| ≤ B)
    (step : ∀ p q t : ℝ, l ≤ p → t ∈ Icc p q → q-p ≤ δ →
      ∀ g : Profile, Initial g → (∀ i x, |g i x| ≤ 2 * (s/l) * B) →
        ∃ w : Bundle, Solves w p q ∧ Starts w t g)
    (hu : Solves u a b) (hs : s ∈ Icc a b) (he : Starts u s f)
    {p q : ℝ} (hp : l ≤ p) (hpa : p ≤ a) (hbq : b ≤ q)
    (hdp : a-p ≤ δ) (hdq : q-b ≤ δ) :
    ∃ w : Bundle, Solves w p q ∧ Starts w s f := by
  have hab := hs.1.trans hs.2
  have hla := hp.trans hpa
  have hleft : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hright : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hbound := slice_estimate est hl hla hu hs he hB hf
  obtain ⟨v,hv,hev⟩ := step p a a hp (right_mem_Icc.mpr hpa) hdp (slice u a)
    (hu.initial hleft) (hbound a hleft)
  obtain ⟨w,hw,hew⟩ := step b q b (hla.trans hab) (left_mem_Icc.mpr hbq) hdq (slice u b)
    (hu.initial hright) (hbound b hright)
  have eleft : ∀ i x, v i (a,x) = u i (a,x) := hev
  have eright : ∀ i x, glue v u a i (b,x) = w i (b,x) :=
    fun i x => (glue_right eleft hab i x).trans (hew i x).symm
  refine ⟨glue (glue v u a) w b,
    (hv.glue hu hpa hab eleft).glue hw (hpa.trans hab) hbq eright,?_⟩
  intro i x
  exact (glue_left _ _ hs.2 i x).trans ((glue_right eleft hs.1 i x).trans (he i x))

theorem strip_exists (localEx : LocalExistence) (est : Estimate)
    (hl : 0 < l) (hs : s ∈ Icc l r) (hf : Initial f) :
    ∃ u : Bundle, Solves u l r ∧ Starts u s f := by
  obtain ⟨B,hB,hfB⟩ := hf.bounded
  have hR : B ≤ 2 * (s/l) * B := by
    have h : 1 ≤ s/l := (one_le_div hl).mpr hs.1
    exact le_mul_of_one_le_left hB (by linarith)
  obtain ⟨δ,hδ,step⟩ := localEx l (2 * (s/l) * B) hl (hB.trans hR)
  have iterate (n : ℕ) : ∀ p q : ℝ, l ≤ p → s ∈ Icc p q →
      s-p ≤ n*δ → q-s ≤ n*δ → ∃ u : Bundle, Solves u p q ∧ Starts u s f := by
    induction n with
    | zero =>
      intro p q hp hsp hdp hdq
      norm_num at hdp hdq
      exact step p q s hp hsp (by linarith) f hf (fun i x => (hfB i x).trans hR)
    | succ n ih =>
      intro p q hp hsp hdp hdq
      push_cast at hdp hdq
      let a := max p (s - n*δ)
      let b := min q (s + n*δ)
      have hpa : p ≤ a := le_max_left _ _
      have hbq : b ≤ q := min_le_left _ _
      have hstep : 0 ≤ (n:ℝ)*δ := by positivity
      have hs' : s ∈ Icc a b :=
        ⟨max_le hsp.1 (by linarith), le_min hsp.2 (by linarith)⟩
      have hda : s-a ≤ n*δ := by linarith only [show s-n*δ ≤ a from le_max_right _ _]
      have hdb : b-s ≤ n*δ := by linarith only [show b ≤ s+n*δ from min_le_right _ _]
      obtain ⟨u,hu,he⟩ := ih a b (hp.trans hpa) hs' hda hdb
      apply extend_both est hl hB hfB step hu hs' he hp hpa hbq
      · apply sub_le_iff_le_add.mpr
        exact max_le (by linarith) (by linarith)
      have hqb : q-δ ≤ b := le_min (by linarith) (by linarith)
      linarith
  obtain ⟨n,hn⟩ := exists_nat_ge ((r-l)/δ)
  have hk := (div_le_iff₀ hδ).mp hn
  exact iterate n l r le_rfl hs (by linarith [hs.2]) (by linarith [hs.1])

#print axioms strip_exists

end ADM.Gowdy.Cross.Char
