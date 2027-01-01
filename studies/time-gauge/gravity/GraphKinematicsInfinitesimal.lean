import GraphKinematicsSpatial

/-! # Weak spatial-normal bracket on the joint first-order domain -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
variable (s : Positions D E)

theorem weak_graph {q : Tensor D} {W : s.Potential} {T : s.Operator}
    (h : s.Develops q W T) {x y : E} (hxy : (x,y) ∈ s.closedGraph T) (b : D) :
    ⟪y,s.J b⟫_ℂ = ⟪x,T (s.insertion b)⟫_ℂ := by
  have he : s.closedGraph T ⊆ {p : E × E | ⟪p.2,s.J b⟫_ℂ = ⟪p.1,T (s.insertion b)⟫_ℂ} := by
    apply closure_minimal _ (isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const))
    rintro _ ⟨u,rfl⟩
    exact h.symm u (s.insertion b)
  exact he hxy

/-- `U` is the spatial action along a real flow. If the lapse transforms
by inverse pullback then `Z` here is H at the *positive* Lie derivative
of the lapse. Neither orbit of a Hamiltonian output has to be differentiated. -/
theorem infinitesimal {q : ℝ → Tensor D} {W : ℝ → s.Potential} {T : ℝ → s.Operator}
    {U : ℝ → E ≃ₗᵢ[ℂ] E} (hd : ∀ t, s.Develops (q t) (W t) (T t))
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (s.Transport (q 0) (q t) (W 0) (W t)
      (U t).toLinearIsometry.toContinuousLinearMap))
    (h₀ : ∀ x, U 0 x = x) (hinv : ∀ t x, U (-t) x = (U t).symm x)
    (a b : D) {X Y Z : E}
    (ha : HasDerivAt (fun t => U t (s.J a)) X 0)
    (hb : HasDerivAt (fun t => U t (s.J b)) Y 0)
    (hz : HasDerivAt (fun t => T t (s.insertion b)) (-Z) 0) :
    ⟪X,T 0 (s.insertion b)⟫_ℂ + ⟪T 0 (s.insertion a),Y⟫_ℂ = ⟪s.J a,Z⟫_ℂ := by
  let A := T 0 (s.insertion a)
  have hm : HasDerivAt (fun t : ℝ => U (-t) (s.J b)) (-Y) 0 := by
    have h' : HasDerivAt (fun t => U t (s.J b)) Y (-(0:ℝ)) := by simpa using hb
    simpa only [Function.comp_def,neg_one_smul] using h'.scomp 0 (hasDerivAt_neg (0:ℝ))
  have he : (fun t => ⟪A,U (-t) (s.J b)⟫_ℂ) =ᶠ[𝓝 (0:ℝ)]
      (fun t => ⟪U t (s.J a),T t (s.insertion b)⟫_ℂ) := by
    filter_upwards [h] with t ht
    obtain ⟨v⟩ := ht
    have hp : (s.J a,A) ∈ s.closedGraph (T 0) :=
      subset_closure ⟨s.insertion a,rfl⟩
    have he' : (U t (s.J a),U t A) ∈ s.closedGraph (T t) :=
      v.transport (hd 0) (hd t) hp
    rw [hinv,← (U t).inner_map_map,(U t).apply_symm_apply,s.weak_graph (hd t) he']
  have k := ((hasDerivAt_const (0:ℝ) A).inner ℂ hm).unique
    ((ha.inner ℂ hz).congr_of_eventuallyEq he)
  rw [inner_zero_left,add_zero,inner_neg_right,h₀,inner_neg_right] at k
  dsimp only [A] at k
  linear_combination -k

end Positions
#print axioms Positions.weak_graph
#print axioms Positions.infinitesimal
end ADM.GraphKinematics
