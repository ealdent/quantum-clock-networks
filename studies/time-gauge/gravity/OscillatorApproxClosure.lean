import OscillatorApproxStability

/-! # Exact residual graph closure for arbitrary Hilbert initial data -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- A value and a residual estimate in norm, with no domain assumptions on Ψ. -/
structure Fit (m c : ℝ) (Ψ : R → Space) (F : R → P) (σ r : R) (ε : ℝ) : Prop where
  value : ‖embed (F σ) - Ψ σ‖ < ε
  equation : ‖residual m c F σ r‖ < ε

def GraphClosure (m c : ℝ) (Ψ : R → Space) : Prop :=
  ∀ (W : Submodule ℝ R) [FiniteDimensional ℝ W] (K : Band) (M ε : ℝ), 0 < ε →
    ∃ F, Section F ∧ ∀ x : Sample K M, x.σ ∈ W → x.r ∈ W → Fit m c Ψ F x.σ x.r ε

variable {m c : ℝ} {Ψ : R → Space}

theorem GraphClosure.segment (h : GraphClosure m c Ψ) : SegmentClosure m c Ψ := by
  intro σ τ hσ hτ ε he
  let W := Submodule.span ℝ ({σ,τ} : Set R)
  letI : FiniteDimensional ℝ W := (Submodule.fg_iff_finiteDimensional W).mp
    (Submodule.fg_span ((Set.finite_singleton τ).insert σ))
  have a : σ ∈ W := Submodule.subset_span (by simp)
  have b : τ ∈ W := Submodule.subset_span (by simp)
  obtain ⟨K,k⟩ := (segment_joint σ (τ-σ)).band isCompact_Icc (fun _ ht => positive_segment hσ hτ ht)
  obtain ⟨M,g⟩ := torus_bound (τ-σ)
  obtain ⟨A,ha,w⟩ := h W K M ε he
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Fit m c Ψ A (σ+t • (τ-σ)) (τ-σ) ε :=
    w ⟨_,_,k t ht,g⟩ (W.add_mem a (W.smul_mem t (W.sub_mem b a))) (W.sub_mem b a)
  refine ⟨A,ha,?_,?_,fun t ht => (e t ht).equation⟩
  · simpa only [zero_smul,add_zero] using (e 0 (Set.left_mem_Icc.mpr zero_le_one)).value
  · simpa only [one_smul,add_sub_cancel] using (e 1 (Set.right_mem_Icc.mpr zero_le_one)).value

theorem in_closure (u : Solution m c Ψ) : GraphClosure m c Ψ := by
  intro W _ K M ε he
  have hp : 0 < ε/2 := by positivity
  obtain ⟨p,hp'⟩ := embed_dense.exists_dist_lt (Ψ 1) hp
  obtain ⟨A,ha,h⟩ := sequence m u.speed 1 p W
  obtain ⟨n,hn⟩ := (h K M _ hp).exists
  refine ⟨A n,ha n,fun x hσ hr => ?_⟩
  have a := hn x hσ hr
  refine ⟨?_,a.equation.trans (half_lt_self he)⟩
  rw [u.propagate Fixed.one_positive x.positive,← dist_eq_norm]
  apply (dist_triangle _ (state m c 1 x.σ (embed p)) _).trans_lt
  rw [(state m c 1 x.σ).isometry.dist_eq,dist_comm (embed p),dist_eq_norm]
  exact (add_lt_add a.value hp').trans_eq (add_halves ε)

/-- Equivalence without ambient continuity, differentiability or boundedness hypotheses. -/
theorem closure_iff (hc : c ≠ 0) : Solution m c Ψ ↔ GraphClosure m c Ψ :=
  ⟨in_closure,fun h => h.segment.solution hc⟩

theorem segment_iff (hc : c ≠ 0) : Solution m c Ψ ↔ SegmentClosure m c Ψ :=
  ⟨fun u => (in_closure u).segment,fun h => h.solution hc⟩

#print axioms GraphClosure.segment
#print axioms in_closure
#print axioms closure_iff
#print axioms segment_iff
end ADM.Quantum.HalfFock.Oscillator.Approx
