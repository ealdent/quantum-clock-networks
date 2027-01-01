import SliceRatio

/-! # Commutator bounds stable under normalization and controlled limits -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {A : Type*} [NormedRing A] {R : A → ℝ → Prop} {Y Z D N V : A} {L M : ℝ}

/-- The cost controls a commutator with any bounded operator, by comparison
with those of a set of basic observables. It can be chosen separately at every time. -/
structure Controlled (R : A → ℝ → Prop) (Y : A) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  estimate : ∀ b : A, ∀ d : ℝ, 0 ≤ d →
    (∀ X w, R X w → defect X b ≤ w*d) → defect Y b ≤ L*d

theorem Controlled.atom (h : R Y L) (hL : 0 ≤ L) : Controlled R Y L :=
  ⟨hL,fun _ _ _ a => a _ _ h⟩

theorem Controlled.direct (h : ∀ b, Commute Y b) : Controlled R Y 0 := by
  refine ⟨le_rfl,fun b _ _ _ => ?_⟩
  simp [defect,(h b).eq]

theorem Controlled.ratio (hn : Controlled R N L) (hd : Controlled R D M)
    (e : D * Y = N) (hi : V * D = 1) :
    Controlled R Y (conditioning V Y * (L + M)) := by
  have hv := conditioning_nonneg V Y
  refine ⟨mul_nonneg hv (add_nonneg hn.nonneg hd.nonneg), fun b d h h' => ?_⟩
  rw [mul_assoc,add_mul]
  exact (ratio_bound e hi _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hn.estimate b d h h') (hd.estimate b d h h')) hv)

theorem Controlled.cross {S : A → ℝ → Prop}
    (hy : Controlled R Y L) (hz : Controlled S Z M) {d : ℝ} (hd : 0 ≤ d)
    (nn : ∀ B w, R B w → 0 ≤ w)
    (e : ∀ B w, R B w → ∀ C v, S C v → defect B C ≤ w * d * v) :
    defect Y Z ≤ L * d * M := by
  rw [mul_assoc]
  refine hy.estimate _ _ (mul_nonneg hd hz.nonneg) ?_
  intro B w hw
  rw [defect_swap,← mul_assoc,mul_comm (w*d)]
  refine hz.estimate _ _ (mul_nonneg (nn B w hw) hd) ?_
  intro C v hv
  rw [defect_swap,mul_comm v]
  exact e B w hw C v hv

theorem Controlled.limit {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → A}
    (h : ∀ i, Controlled R (X i) L) (hy : Tendsto X l (𝓝 Y)) :
    Controlled R Y L := by
  obtain ⟨i, _⟩ := Filter.nonempty_of_mem (univ_mem : Set.univ ∈ l)
  refine ⟨(h i).nonneg, fun b d hd hs => ?_⟩
  exact le_of_tendsto (((hy.mul tendsto_const_nhds).sub
    (tendsto_const_nhds.mul hy)).norm.pow 2)
    (Eventually.of_forall fun i => (h i).estimate b d hd hs)
#print axioms Controlled.atom
#print axioms Controlled.direct
#print axioms Controlled.ratio
#print axioms Controlled.cross
#print axioms Controlled.limit

end ADM.Slice
