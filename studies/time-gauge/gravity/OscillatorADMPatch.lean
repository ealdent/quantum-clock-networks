import OscillatorADMSequence

/-! # The compact-open graph on the actual ADM joint cylinder test space -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}

open HalfFock.Oscillator.Profile (state)
open HalfFock.Oscillator.Approx.Smoothing (CompactSet trial allowed compact_graph compact_image)
variable {S T : Set R}


/-- One fixed sequence for every compact set of clocks and directions. -/
def approximating (m c : ℝ) (σ₀ : R) (p : P) (n : ℕ) : tests m :=
  lift m (allowed m (rateH c) σ₀ p n)

theorem compact_core (hm : 0 < m) (hc : rateH c ≠ 0) (σ₀ : R) (p : P)
    (h : CompactSet S) (k : CompactSet T) (hp : ∀ σ ∈ S, Positive σ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ σ, ∀ a : σ ∈ S, ∀ r ∈ T,
      Fits hm c (fun s => state m (rateH c) σ₀ s (embed p)) (approximating m c σ₀ p n)
        (hp σ a) r ε := by
  filter_upwards [compact_graph m hc σ₀ p h k hp _ he] with n hn σ a r b
  apply (fits_iff hm c _ (lift_spec m (allowed _ _ _ _ n)) (hp σ a) r ε).mpr
  exact ⟨(hn σ a r b).value,(hn σ a r b).equation⟩

/-- The approximant is an ADM test wave. Both profiles are allowed to
range through arbitrary compact sets in the uniform norm. -/
def CompactClosure (hm : 0 < m) (c : ℝ) (Ψ : R → Space) : Prop :=
  ∀ S T : Set R, CompactSet S → CompactSet T → ∀ hp : ∀ σ ∈ S, Positive σ,
    ∀ ε : ℝ, 0 < ε → ∃ v : tests m, ∀ σ, ∀ a : σ ∈ S, ∀ r ∈ T, Fits hm c Ψ v (hp σ a) r ε

theorem compact_of_solution (hm : 0 < m) (u : Solution m (rateH c) Ψ) :
    CompactClosure hm c Ψ := by
  intro S T h k hp ε he
  have e : 0 < ε/2 := by positivity
  obtain ⟨p,b⟩ := HalfFock.embed_dense.exists_dist_lt (Ψ 1) e
  obtain ⟨n,w⟩ := (compact_core hm u.speed 1 p h k hp _ e).exists
  refine ⟨approximating m c 1 p n,fun σ a r d => ?_⟩
  obtain ⟨f,g⟩ := w σ a r d
  refine ⟨?_,g.trans (half_lt_self he)⟩
  rw [u.propagate HalfFock.Oscillator.Profile.Fixed.one_positive (hp σ a),← dist_eq_norm]
  apply (dist_triangle _ (state m (rateH c) 1 σ (embed p)) _).trans_lt
  rw [(state m (rateH c) 1 σ).isometry.dist_eq,dist_comm (embed p),dist_eq_norm]
  exact (add_lt_add f b).trans_eq (add_halves ε)

theorem compact_segments (hm : 0 < m) (u : CompactClosure hm c Ψ) :
    SegmentClosure m (rateH c) Ψ := by
  intro σ τ hσ hτ ε he
  let S := (fun t : ℝ => σ + t • (τ-σ)) '' Set.Icc (0:ℝ) 1
  have h : CompactSet S := compact_image (segment_joint σ (τ-σ)) isCompact_Icc
  have k : CompactSet {τ-σ} := by rw [CompactSet,Set.image_singleton]; exact isCompact_singleton
  have hp : ∀ s ∈ S, Positive s := by
    rintro _ ⟨t,ht,rfl⟩
    exact HalfFock.Oscillator.Profile.positive_segment hσ hτ ht
  obtain ⟨v,a⟩ := u S _ h k hp ε he
  have b (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Fit m (rateH c) Ψ (sectionOf v) (σ + t • (τ-σ)) (τ-σ) ε :=
    (fits_iff hm c Ψ (joint v) _ _ _).mp
      (a _ ⟨t,ht,rfl⟩ _ (Set.mem_singleton _))
  refine ⟨sectionOf v,(joint v).section_mem,?_,?_,fun t ht => (b t ht).equation⟩
  · simpa only [zero_smul,add_zero] using (b 0 (Set.left_mem_Icc.mpr zero_le_one)).value
  · simpa only [one_smul,add_sub_cancel] using (b 1 (Set.right_mem_Icc.mpr zero_le_one)).value

theorem compact_solution (hm : 0 < m) (hc : rateH c ≠ 0) :
    CompactClosure hm c Ψ ↔ Solution m (rateH c) Ψ :=
  ⟨fun h => (compact_segments hm h).solution hc,compact_of_solution hm⟩

#print axioms compact_core
#print axioms compact_of_solution
#print axioms compact_segments
#print axioms compact_solution
end WaveGraph
end ADM.Quantum.Response
