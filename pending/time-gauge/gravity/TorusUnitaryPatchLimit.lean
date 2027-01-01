import TorusUnitaryPatchCauchy

/-! # Uniform strong limits of unitary two-time propagators -/

noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {l : Filter ι} {a δ : ℝ}

/-- A strongly continuous unitary propagator on the real line with uniform
strong convergence on the requested closed window. -/
structure Limit (U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E) (l : Filter ι) (a : ℝ) where
  W : ℝ → ℝ → E ≃ₗᵢ[ℂ] E
  compose : ∀ r s t x, W s t (W r s x) = W r t x
  joint : ∀ x, Continuous (fun p : ℝ × ℝ => W p.1 p.2 x)
  uniform : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    ∀ s t : ℝ, |s| ≤ a → |t| ≤ a → ‖U i s t x - W s t x‖ < ε

namespace Limit
variable {U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E} (L : Limit U l a)

theorem start (t : ℝ) (x : E) : L.W t t x = x :=
  (L.W t t).injective (L.compose t t t x)

theorem reverse (s t : ℝ) : (L.W s t).symm = L.W t s := by
  refine LinearIsometryEquiv.ext fun x => (L.W s t).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply,L.compose,L.start]

theorem tendsto (x : E) {s t : ℝ} (hs : |s| ≤ a) (ht : |t| ≤ a) :
    Tendsto (fun i => U i s t x) l (𝓝 (L.W s t x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [L.uniform x ε hε] with i hi
  rw [dist_eq_norm]
  exact hi s t hs ht

theorem tendstoUniformlyOn (x : E) :
    TendstoUniformlyOn (fun i (p : ℝ × ℝ) => U i p.1 p.2 x)
      (fun p => L.W p.1 p.2 x) l (Icc (-a) a ×ˢ Icc (-a) a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [L.uniform x ε hε] with i hi p hp
  rw [dist_comm,dist_eq_norm]
  exact hi _ _ (abs_le.mpr hp.1) (abs_le.mpr hp.2)

end Limit

namespace Patch
variable [CompleteSpace E] [l.NeBot] {U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E}

/-- Simultaneous strong convergence in both time directions gives surjectivity.
In particular the strong limit remains a unitary. -/
theorem assemble (a : ℝ)
    (hm : ∀ i r s t x, U i s t (U i r s x) = U i r t x)
    (hc : ∀ i x, Continuous (fun p : ℝ × ℝ => U i p.1 p.2 x))
    (hk : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l,
      ∀ s t : ℝ, dist (U p.1 s t x) (U p.2 s t x) < ε) :
    Nonempty (Limit U l a) := by
  have hex (s t : ℝ) (x : E) : ∃ y : E, Tendsto (fun i => U i s t x) l (𝓝 y) := by
    refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff'.mpr
      (Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε hε => ?_))
    filter_upwards [hk x ε hε] with p hp
    exact hp s t
  choose V hv using hex
  have huni (x : E) : TendstoUniformly (fun i (p : ℝ × ℝ) => U i p.1 p.2 x)
      (fun p => V p.1 p.2 x) l := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨_,hi,_,hj,hij⟩ := eventually_prod_iff.mp (hk x (ε/2) (half_pos hε))
    filter_upwards [hi] with i h₁ p
    rw [dist_comm]
    refine lt_of_le_of_lt (le_of_tendsto
      (tendsto_const_nhds.dist (hv p.1 p.2 x)) ?_) (half_lt_self hε)
    filter_upwards [hj] with j h₂
    exact (hij h₁ h₂ p.1 p.2).le
  have hcomp (r s t : ℝ) (x : E) : V s t (V r s x) = V r t x := by
    refine tendsto_nhds_unique ((hv s t (V r s x)).congr_dist ?_) (hv r t x)
    refine (tendsto_iff_dist_tendsto_zero.mp (hv r s x)).congr' ?_
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [← hm i r s t x,(U i s t).isometry.dist_eq,dist_comm]
  have h0 (t : ℝ) (x : E) : V t t x = x := by
    refine tendsto_nhds_unique (hv t t x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ?_))
    exact ((U i t t).injective (hm i t t t x)).symm
  let W (s t : ℝ) : E ≃ₗᵢ[ℂ] E := {
    toFun := V s t
    invFun := V t s
    left_inv := fun x => (hcomp s t s x).trans (h0 s x)
    right_inv := fun x => (hcomp t s t x).trans (h0 t x)
    map_add' := fun x y => tendsto_nhds_unique (hv s t (x+y))
      (((hv s t x).add (hv s t y)).congr' (Eventually.of_forall fun i => (map_add (U i s t) x y).symm))
    map_smul' := fun c x => tendsto_nhds_unique (hv s t (c • x))
      ((tendsto_const_nhds.smul (hv s t x)).congr'
        (Eventually.of_forall fun i => (map_smul (U i s t) c x).symm))
    norm_map' := fun x => tendsto_nhds_unique (hv s t x).norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((U i s t).norm_map x).symm))
  }
  refine ⟨⟨W,hcomp,fun x => (huni x).continuous (Eventually.of_forall fun i => hc i x),?_⟩⟩
  intro x ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (huni x) ε hε] with i hi s t _ _
  rw [← dist_eq_norm,dist_comm]
  exact hi (s,t)

#print axioms assemble
#print axioms Limit.reverse
#print axioms Limit.tendstoUniformlyOn
end Patch

end ADM.Quantum.TorusUnitary
