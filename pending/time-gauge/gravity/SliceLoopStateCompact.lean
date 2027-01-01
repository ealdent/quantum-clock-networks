import SliceLoopStateRegular
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Compact state orbits in a stronger norm -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

variable {D' : Type} [NormedAddCommGroup D'] [NormedSpace ℂ D'] [CompleteSpace D']
  {K : Set D'} {ι : D' →L[ℂ] E}

omit [CompleteSpace E] in
private theorem compact_bound (A : ℕ → D' →L[ℂ] E) (hK : IsCompact K)
    (hA : ∀ v, Tendsto (fun n => ‖A n v‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    (v : ℕ → D') (hv : ∀ n, v n ∈ K) : ∃ n, ‖A n (v n)‖ < ε := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) (fun w => by
    obtain ⟨C,h⟩ := (hA w).bddAbove_range
    exact ⟨C,fun n => h (mem_range_self n)⟩)
  obtain ⟨u,_,φ,hφ,hu⟩ := hK.tendsto_subseq hv
  have hlim : Tendsto (fun n => C*‖v (φ n)-u‖ + ‖A (φ n) u‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((hu.sub_const u).norm.const_mul C).add ((hA u).comp hφ.tendsto_atTop))
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨φ n,lt_of_le_of_lt ?_ hn⟩
  calc
    ‖A (φ n) (v (φ n))‖ ≤ ‖A (φ n) (v (φ n)) - A (φ n) u‖ + ‖A (φ n) u‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [← map_sub]
      exact add_le_add_right (((A (φ n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) _

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
/-- Pointwise first-order cancellation on a Banach domain suffices on
each graph-compact family. The inclusion ι only needs to be bounded. -/
theorem Small.compact (hT : ∀ a : D', Small T F r {ι a}) (hK : IsCompact K) :
    Small T F r (ι '' K) := by
  intro ε he
  by_contra! hbad
  have aux (δ : ℝ) (hδ : 0 < δ) :
      ∃ B ∈ EU F spatial, (∀ u, ‖jet B u - jet (horizontal r) u‖ < δ) ∧
      ∃ t, |t-r| < δ ∧ ∃ v ∈ K, ε * |t-r| < error T r B t (ι v) := by
    obtain ⟨B,hB,hj,t,ht,a,⟨v,hv,rfl⟩,h⟩ := hbad δ hδ
    exact ⟨B,hB,hj,t,ht,v,hv,h⟩
  choose B hb hj t ht v hv h using fun n : ℕ =>
    aux (1/((n:ℝ)+1)) (by positivity)
  have hp (n : ℕ) : 0 < |t n-r| := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro hn
    have h' := h n
    rw [hn,error,forward_zero,T.refl,sub_self,sub_self,norm_zero,abs_zero,mul_zero] at h'
    exact lt_irrefl _ h'
  let A : ℕ → D' →L[ℂ] E := fun n => (|t n-r|)⁻¹ •
    (((T.move (horizontal (t n)) (horizontal r)).toLinearIsometry.toContinuousLinearMap -
      (forward T r (B n) (t n)).toLinearIsometry.toContinuousLinearMap).comp ι)
  have hnorm (n : ℕ) (w : D') : ‖A n w‖ = error T r (B n) (t n) (ι w) / |t n-r| := by
    rw [div_eq_inv_mul]
    simp only [A,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Real.norm_eq_abs,abs_abs]
    rfl
  have hl (w : D') : Tendsto (fun n => ‖A n w‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro η hη
    obtain ⟨δ,hδ,hs⟩ := hT w _ (half_pos hη)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
      with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),hnorm]
    exact lt_of_le_of_lt ((div_le_iff₀ (hp n)).mpr
      (hs _ (hb n) (fun u => (hj n u).trans hn) _ ((ht n).trans hn) _ rfl)) (half_lt_self hη)
  obtain ⟨n,hn⟩ := compact_bound A hK hl he v hv
  rw [hnorm,div_lt_iff₀ (hp n)] at hn
  exact hn.not_ge (h n).le

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
theorem StrongTime.compact {S : Set E} (ha : horizontal r ∈ EU F spatial)
    (hT : ∀ v : D', StrongTime T F r {ι v}) (hK : IsCompact K) (hs : S ⊆ ι '' K) :
    Small T F r S :=
  (Small.compact (fun v => (hT v).small ha) hK).mono hs

#print axioms Small.compact
#print axioms StrongTime.compact
end ADM.Slice.Holonomy.State
