import GowdyCrossLipschitz

/-! # Continuity and uniqueness for the two coupled modes -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

theorem periodic_at (h : OnStrip u l r) (i : Face) {t : ℝ} (ht : t ∈ Icc l r)
    (x : ℝ) : u i (t,x+2*π) = u i (t,x) := h.periodic i t ht x

theorem OnStrip.source (h : OnStrip u l r) (hl : 0 < l) :
    OnStrip (Char.source u) l r where
  cont i := by
    have ht : ∀ p ∈ Icc l r ×ˢ (Set.univ : Set ℝ), (2:ℝ)*p.1 ≠ 0 :=
      fun p hp => (mul_pos zero_lt_two (hl.trans_le hp.1.1)).ne'
    unfold Char.source force value
    refine ContinuousOn.add (ContinuousOn.div ((h.cont _).add (h.cont _)).neg
      (continuous_const.mul continuous_fst).continuousOn ht) ?_
    split
    · exact (h.cont _).mul (h.cont _)
    · exact (h.cont _).neg.mul (h.cont _)
  periodic i t ht x := by
    change force t (value u t (x+2*π)) i = _
    rw [show value u t (x+2*π) = value u t x by
      funext j
      exact periodic_at h j ht x]
    rfl

theorem OnStrip.variation (h : OnStrip u l r) (k : OnStrip v l r) (hl : 0 < l) :
    OnStrip (Char.variation u v) l r where
  cont i := by
    have ht : ∀ p ∈ Icc l r ×ˢ (Set.univ : Set ℝ), (2:ℝ)*p.1 ≠ 0 :=
      fun p hp => (mul_pos zero_lt_two (hl.trans_le hp.1.1)).ne'
    unfold Char.variation
    refine ContinuousOn.add (ContinuousOn.div ((k.cont _).add (k.cont _)).neg
      (continuous_const.mul continuous_fst).continuousOn ht) ?_
    split
    · exact ((k.cont _).mul (h.cont _)).add ((h.cont _).mul (k.cont _))
    · exact (((k.cont _).mul (h.cont _)).add ((h.cont _).mul (k.cont _))).neg
  periodic i t ht x := by
    simp only [Char.variation,periodic_at h _ ht,periodic_at k _ ht]

theorem variation_sub (u v w : Bundle) :
    variation u (v - w) = variation u v - variation u w := by
  funext i p
  simp only [variation,Pi.sub_apply]
  split <;> ring

theorem uniqueness (h : Stability) : Uniqueness := by
  intro u v l r s hu hv hl hs hi
  obtain ⟨M,hM,hm⟩ := hu.strip.bounded
  obtain ⟨N,hN,hn⟩ := hv.strip.bounded
  have hk := rate_pos hl (add_nonneg hM hN)
  obtain ⟨C,_,hc⟩ := h l r (rate l (M+N)) hl (hs.1.trans hs.2) hk.le
  have he : BoundedBy (u-v) l r (C*(0+0)) := by
    refine hc hs le_rfl le_rfl (hu.strip.sub hv.strip) (hu.along.sub hv.along) ?_ ?_
    · intro i x
      simp [hi]
    · intro i t x A ht hd
      rw [add_zero]
      exact source_lipschitz hl ht.1 (fun j => (hm j t x ht).trans (by linarith))
        (fun j => (hn j t x ht).trans (by linarith)) hd i
  intro i t x ht
  have hw := he i t x ht
  simp only [Pi.sub_apply,add_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hw
  exact hw

#print axioms periodic_at
#print axioms OnStrip.source
#print axioms OnStrip.variation
#print axioms variation_sub
#print axioms uniqueness

end ADM.Gowdy.Cross.Char
