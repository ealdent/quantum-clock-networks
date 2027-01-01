import HorizontalGaugeCost

/-! # Closed graph argument on one Banach space of superpositions

A symmetric densely defined operator need not preserve its own domain.
If a Banach space maps continuously into the Hilbert space with image
in that domain, the composite is nevertheless continuous. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Disk
variable {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    {D : Submodule ℂ E}

/-- A single dense family of weak graph tests suffices. -/
theorem continuous (H : D →ₗ[ℂ] E) (hd : Dense (D : Set E))
    (hs : ∀ a b : D, ⟪H a,b.val⟫_ℂ = ⟪a.val,H b⟫_ℂ)
    (J : P →L[ℂ] E) (hm : ∀ p, J p ∈ D) :
    Continuous fun p => H ⟨J p,hm p⟩ := by
  let K := H.comp (J.toLinearMap.codRestrict D hm)
  have he : (K.graph : Set (P × E)) =
      ⋂ b : D, {p | ⟪p.2,b.val⟫_ℂ = ⟪J p.1,H b⟫_ℂ} := by
    ext p
    rw [Set.mem_iInter]
    change p ∈ K.graph ↔ _
    rw [LinearMap.mem_graph_iff]
    constructor
    · intro h b
      change ⟪p.2,b.val⟫_ℂ = _
      rw [h]
      exact hs ⟨J p.1,hm _⟩ b
    · intro h
      have he' : Set.EqOn (fun v => ⟪p.2 - K p.1,v⟫_ℂ) (fun _ => 0) D := by
        intro v hv
        change ⟪p.2 - K p.1,v⟫_ℂ = 0
        rw [inner_sub_left,sub_eq_zero]
        exact (h ⟨v,hv⟩).trans (hs ⟨J p.1,hm _⟩ ⟨v,hv⟩).symm
      have he'' := he'.closure (continuous_const.inner continuous_id) continuous_const
      rw [hd.closure_eq] at he''
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (he'' (Set.mem_univ (p.2 - K p.1))))
  apply K.continuous_of_isClosed_graph
  rw [he]
  exact isClosed_iInter fun b => isClosed_eq (continuous_snd.inner continuous_const)
    ((J.continuous.comp continuous_fst).inner continuous_const)

abbrev Coeff := BoundedContinuousFunction ℕ ℂ

variable {y : ℕ → E}

omit [CompleteSpace E] in
private theorem summand (hy : Summable (fun j => ‖y j‖)) (a : Coeff) :
    Summable (fun j => ‖a j • y j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hy.mul_left ‖a‖)
  intro j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm j) (norm_nonneg _)

private def linear (hy : Summable (fun j => ‖y j‖)) : Coeff →ₗ[ℂ] E where
  toFun a := ∑' j, a j • y j
  map_add' a b := by
    simpa only [BoundedContinuousFunction.add_apply,add_smul] using
      ((summand hy a).of_norm.tsum_add (summand hy b).of_norm)
  map_smul' z a := by
    simpa only [BoundedContinuousFunction.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
      using (summand hy a).of_norm.tsum_const_smul z

def pack (hy : Summable (fun j => ‖y j‖)) : Coeff →L[ℂ] E :=
  (linear hy).mkContinuous (∑' j, ‖y j‖) (by
    intro a
    refine (norm_tsum_le_tsum_norm (summand hy a)).trans ?_
    rw [mul_comm,← tsum_mul_left]
    apply (summand hy a).tsum_le_tsum _ (hy.mul_left ‖a‖)
    intro j
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm j) (norm_nonneg _))

private def single (j : ℕ) (c : ℂ) : Coeff :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k => if k = j then c else 0,continuous_of_discreteTopology⟩ ‖c‖ (by
      intro k i
      simp only [ContinuousMap.coe_mk]
      split <;> split <;> simp)

private theorem single_bound (j : ℕ) (c : ℂ) : ‖single j c‖ ≤ ‖c‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro k
  change ‖if k = j then c else 0‖ ≤ ‖c‖
  split <;> simp

private theorem pack_single (hy : Summable (fun j => ‖y j‖)) (j : ℕ) (c : ℂ) :
    pack hy (single j c) = c • y j := by
  change ∑' k, (single j c) k • y k = _
  rw [tsum_eq_single j]
  · change (if j = j then c else 0) • y j = _
    simp
  · intro k hk
    change (if k = j then c else 0) • y k = _
    simp [hk]

theorem contains (hy : Summable (fun j => ‖y j‖))
    (hm : ∀ a : Coeff, (∑' j, a j • y j) ∈ D) (j : ℕ) (c : ℂ) :
    c • y j ∈ D := by
  rw [← pack_single hy]
  exact hm _

/-- No stability under an operator, weak differentiability claim or
bound in the operator graph norm is part of the disk hypothesis. -/
theorem automatic (H : D →ₗ[ℂ] E) (hd : Dense (D : Set E))
    (hs : ∀ a b : D, ⟪H a,b.val⟫_ℂ = ⟪a.val,H b⟫_ℂ)
    (hy : Summable (fun j => ‖y j‖)) (hm : ∀ a : Coeff, (∑' j, a j • y j) ∈ D)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (z : ℕ → D)
    (hz : ∀ j, (z j).val = c j • y j) :
    Tendsto (fun j => H (z j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => single j (c j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => single_bound _ _)
      (by simpa using hc.norm)
  have hh : ∀ a, pack hy a ∈ D := hm
  let J (a : Coeff) : D := ⟨pack hy a,hh a⟩
  have h₀ : J 0 = 0 := Subtype.ext (map_zero _)
  have hp : Tendsto (fun j => H (J (single j (c j)))) atTop (𝓝 (H (J 0))) :=
    ((continuous H hd hs (pack hy) hh).tendsto 0).comp ht
  rw [h₀,map_zero] at hp
  exact hp.congr fun j => congrArg H (Subtype.ext ((pack_single hy j (c j)).trans (hz j).symm))

#print axioms continuous
#print axioms pack
#print axioms contains
#print axioms automatic
end Disk
end ADM.MovingGauge.Horizontal
