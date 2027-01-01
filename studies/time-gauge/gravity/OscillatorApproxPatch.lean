import OscillatorApproxCompact

/-! # Explicit affine patches and simultaneous segment approximation -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


def affine {ι : Type} [Fintype ι] (b : R) (d : ι → R) (t : ι → ℝ) : R :=
  b + ∑ i, t i • d i

theorem affine_joint {ι : Type} [Fintype ι] (b : R) (d : ι → R)
    (S : Set (ι → ℝ)) : JointOn (affine b d) S := by
  unfold JointOn
  simp only [affine,map_add,map_sum,map_smul,smul_eq_mul]
  apply Continuous.continuousOn
  refine ((smooth b).continuous.comp continuous_snd).add ?_
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).mul
    ((smooth (d i)).continuous.comp continuous_snd)

variable (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) (p : P)

/-- Compact patches in arbitrary affine coordinates. The coordinates need
not be independent, and the chosen lapse can be transverse to the patch. -/
theorem affine_patch {ι : Type} [Fintype ι] (b : R) (d : ι → R)
    {S : Set (ι → ℝ)} (hs : IsCompact S)
    (hp : ∀ t ∈ S, Profile.Positive (affine b d t))
    (r : R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in refinement, ∀ t ∈ S,
      Error m c σ₀ p (approximant m hc σ₀ p i) (affine b d t) r ε := by
  let W := Submodule.span ℝ (insert b (Set.range d))
  letI : FiniteDimensional ℝ W := (Submodule.fg_iff_finiteDimensional W).mp
    (Submodule.fg_span ((Set.finite_range d).insert b))
  apply compact_direction m hc σ₀ p W (affine_joint b d S) hs hp _ r ε he
  intro t _
  apply Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))

theorem segment_joint (b d : R) :
    JointOn (fun t : ℝ => b + t • d) (Set.Icc 0 1) := by
  unfold JointOn
  simp only [map_add,map_smul,smul_eq_mul]
  exact (((smooth b).continuous.comp continuous_snd).add
    (continuous_fst.mul ((smooth d).continuous.comp continuous_snd))).continuousOn

include hc
/-- One ordinary sequence gives uniform graph convergence along any
finite collection of positive segments and all the requested lapses. -/
theorem segments {ι : Type} [Finite ι] (b e r : ι → R)
    (hb : ∀ i, Profile.Positive (b i)) (he : ∀ i, Profile.Positive (e i)) :
    ∃ A : ℕ → R → P, (∀ n, Section (A n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1,
        Error m c σ₀ p (A n) (b i + t • (e i - b i)) (r i) ε := by
  let W := Submodule.span ℝ (Set.range b ∪ Set.range e ∪ Set.range r)
  letI : FiniteDimensional ℝ W := (Submodule.fg_iff_finiteDimensional W).mp
    (Submodule.fg_span (((Set.finite_range b).union (Set.finite_range e)).union (Set.finite_range r)))
  obtain ⟨A,ha,h⟩ := sequence m hc σ₀ p W
  refine ⟨A,ha,fun ε hε => eventually_all.mpr fun i => ?_⟩
  obtain ⟨K,k⟩ := (segment_joint (b i) (e i - b i)).band isCompact_Icc
    (fun _ ht => positive_segment (hb i) (he i) ht)
  obtain ⟨M,g⟩ := torus_bound (r i)
  have a : b i ∈ W := Submodule.subset_span (.inl (.inl (Set.mem_range_self _)))
  have q : e i ∈ W := Submodule.subset_span (.inl (.inr (Set.mem_range_self _)))
  have u : r i ∈ W := Submodule.subset_span (.inr (Set.mem_range_self _))
  filter_upwards [h K M ε hε] with n hn t ht
  exact hn ⟨_,r i,k t ht,g⟩ (W.add_mem a (W.smul_mem t (W.sub_mem q a))) u

#print axioms affine_patch
#print axioms segments
end ADM.Quantum.HalfFock.Oscillator.Approx
