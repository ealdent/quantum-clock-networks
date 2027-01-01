import TorusUnitaryBase

/-! # Operator-valued Picard evolution with no global norm bound

The continuation argument adapts the local intervals of ScaleQuantumExistence
to the Banach space of bounded operators, with uniqueness proved on vectors.
-/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {A : Path E} {s t : ℝ}

private theorem picard {a b : ℝ} {B : ℝ≥0} (A : Path E) (κ : ℝ)
    (hB : ∀ t ∈ Icc a b, ‖A.action κ t‖ ≤ (B : ℝ))
    (hd : (b - a) * (2 * (B : ℝ)) ≤ 1)
    (hs : s ∈ Ioo a b) (x : E →L[ℂ] E) :
    ∃ U, U s = x ∧ A.Flow κ (Ioo a b) U := by
  let r := ‖x‖₊
  let s' : Icc a b := ⟨s, Ioo_subset_Icc_self hs⟩
  have hp : IsPicardLindelof (fun t => ⇑(A.action κ t)) s' 0 (2 * r) r (B * (2 * r)) B := by
    constructor
    · intro t ht
      exact ((A.action κ t).lipschitz.weaken
        (NNReal.coe_le_coe.mp (hB t ht))).lipschitzOnWith
    · exact fun _ _ => ((A.action_continuous κ).clm_apply continuous_const).continuousOn
    · intro t ht y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [NNReal.coe_mul]
      exact ((A.action κ t).le_opNorm y).trans
        (mul_le_mul (hB t ht) hy (norm_nonneg _) B.coe_nonneg)
    · simp only [s', NNReal.coe_mul, NNReal.coe_two]
      calc
        _ ≤ ((B : ℝ) * (2 * (r : ℝ))) * (b - a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact max_le (sub_le_sub_left hs.1.le b) (sub_le_sub_right hs.2.le a)
        _ = ((b - a) * (2 * (B : ℝ))) * (r : ℝ) := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right hd r.coe_nonneg
        _ = 2 * (r : ℝ) - (r : ℝ) := by ring
  have hx : x ∈ Metric.closedBall 0 (r : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_rfl
  obtain ⟨ψ, he, hψ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  exact ⟨ψ, he, fun t ht =>
    (hψ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem local_flow (A : Path E) (κ t : ℝ) :
    ∃ V : Set ℝ, IsOpen V ∧ Convex ℝ V ∧ t ∈ V ∧
      ∀ s ∈ V, ∀ x : E →L[ℂ] E, ∃ U, U s = x ∧ A.Flow κ V U := by
  let B : ℝ≥0 := ‖A.action κ t‖₊ + 1
  have hB : ‖A.action κ t‖ < (B : ℝ) := by simp [B]
  have hpos : 0 < (B : ℝ) := (norm_nonneg (A.action κ t)).trans_lt hB
  have hfn := Continuous.norm (f:=A.action κ) (A.action_continuous κ)
  have hb : ∀ᶠ u in 𝓝 t, ‖A.action κ u‖ < (B : ℝ) :=
    (hfn.tendsto t).eventually (gt_mem_nhds hB)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  let d := min r (1 / (4 * (B : ℝ)))
  have hd : 0 < d := lt_min hr (by positivity)
  have hd' : d * (4 * (B : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hall := (Metric.closedBall_subset_closedBall (show d ≤ r from min_le_left _ _)).trans hsub
  rw [Real.closedBall_eq_Icc] at hall
  refine ⟨Ioo (t-d) (t+d),isOpen_Ioo,convex_Ioo _ _,⟨sub_lt_self t hd,lt_add_of_pos_right t hd⟩,
    fun _ hs x => ?_⟩
  refine picard (B:=B) A κ (fun _ hu => (hall hu).le) ?_ hs x
  linarith

private def Reaches (A : Path E) (κ s t : ℝ) : Prop :=
  ∀ x : E →L[ℂ] E, ∃ (V : Set ℝ) (f : ℝ → E →L[ℂ] E), IsOpen V ∧ Convex ℝ V ∧
    s ∈ V ∧ t ∈ V ∧ f s = x ∧ A.Flow κ V f

private theorem Reaches.trans {κ u : ℝ}
    (h : A.Reaches κ s t) (g : A.Reaches κ t u) : A.Reaches κ s u := by
  classical
  intro x
  obtain ⟨V,f,hV,cV,hs,ht,hx,hf⟩ := h x
  obtain ⟨D,g,hD,cD,ht',hu,he,hg⟩ := g (f t)
  have eq : EqOn f g (V ∩ D) := (hf.mono inter_subset_left).unique
    (hg.mono inter_subset_right) (hV.inter hD) (cV.inter cD) (show t ∈ V ∩ D from ⟨ht,ht'⟩) he.symm
  have hfg : EqOn (V.piecewise f g) g D := by
    intro r hr
    by_cases hv : r ∈ V
    · exact (V.piecewise_eqOn f g hv).trans (eq ⟨hv,hr⟩)
    · exact V.piecewise_eq_of_notMem f g hv
  refine ⟨V ∪ D,V.piecewise f g,hV.union hD,
    (cV.isPreconnected.union' ⟨t,ht,ht'⟩ cD.isPreconnected).convex,
    Or.inl hs, Or.inr hu,(V.piecewise_eqOn f g hs).trans hx,?_⟩
  intro r hr
  exact hr.elim (hf.congr hV (V.piecewise_eqOn f g) r) (hg.congr hD hfg r)

private theorem reaches (A : Path E) (κ s t : ℝ) : A.Reaches κ s t := by
  have hloc (r : ℝ) (_ : r ∈ (univ : Set ℝ)) :
      ∀ᶠ u in 𝓝[univ] r, A.Reaches κ r u ∧ A.Reaches κ u r := by
    obtain ⟨V,ho,hc,hvr,h⟩ := A.local_flow κ r
    refine ((ho.eventually_mem hvr).filter_mono nhdsWithin_le_nhds).mono fun u hu => ⟨?_,?_⟩
    · intro x
      obtain ⟨ψ,e,hψ⟩ := h r hvr x
      exact ⟨V,ψ,ho,hc,hvr,hu,e,hψ⟩
    · intro x
      obtain ⟨ψ,e,hψ⟩ := h u hu x
      exact ⟨V,ψ,ho,hc,hu,hvr,e,hψ⟩
  exact (isPreconnected_univ.induction₂
    (fun r u => A.Reaches κ r u ∧ A.Reaches κ u r) hloc
    (fun _ _ _ _ _ _ a b => ⟨a.1.trans b.1,b.2.trans a.2⟩)
    (fun _ _ _ _ a => a.symm) (mem_univ s) (mem_univ t)).1

/-- A global operator norm solution for each initial value. -/
theorem exists_flow (A : Path E) (κ s : ℝ) (x : E →L[ℂ] E) :
    ∃ U, U s = x ∧ A.Flow κ univ U := by
  classical
  choose V f ho hc hs ht hx hf using fun t => A.reaches κ s t x
  let U := fun t => f t t
  have heq (t : ℝ) : EqOn U (f t) (V t) := by
    intro u hu
    exact ((hf u).mono inter_subset_left).unique ((hf t).mono inter_subset_right)
      ((ho u).inter (ho t)) ((hc u).inter (hc t)) (show s ∈ V u ∩ V t from ⟨hs u,hs t⟩)
      ((hx u).trans (hx t).symm) ⟨ht u,hu⟩
  exact ⟨U,hx s,fun t _ => (hf t).congr (ho t) (heq t) t (ht t)⟩

#print axioms exists_flow

end Path
end ADM.Quantum.TorusUnitary
