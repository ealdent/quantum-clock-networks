import GraphKinematicsGaussian

/-! # Spatial covariance on the closed graphs

Only truncations of a square-root likelihood must act on the test algebra.
Both the derivative in the auxiliary (spatial) direction and the likelihood
may be unbounded. -/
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

/-- A spatial change of chart. The `left` and `right` factors are bounded
truncations of reciprocal square-root likelihoods. The balance test
involves just scalar positions, with no Hamiltonian in it. -/
structure Transport (q q' : Tensor D) (W W' : s.Potential) (U : E →L[ℂ] E) where
  α : D ≃ₐ[ℂ] D
  real : ∀ a, star (α a) = α (star a)
  symbol : ∀ a b, q'.G (α a) (α b) = α (q.G a b)
  left : ℕ → D
  right : ℕ → D
  sym : ∀ n, star (left n) = left n
  kill_left : ∀ n a, q'.G (left n) a = 0
  kill_right : ∀ n a, q.G (right n) a = 0
  balance : ∀ n a, s.mean (left n * α a) = s.mean (right n * a)
  op : ℕ → E →L[ℂ] E
  lift : ∀ n a, s.J (left n * α a) = op n (s.J a)
  potential : ∀ n a, W'.V (left n * α a) = op n (W.V a)
  strong : ∀ x : E, Tendsto (fun n => op n x) atTop (𝓝 (U x))

def closedGraph (T : s.Operator) : Set (E × E) :=
  closure (Set.range (fun u : ↥(LinearMap.range s.J) => (u.val,T u)))

theorem single {q : Tensor D} {W : s.Potential} {T : s.Operator}
    (h : s.Develops q W T) {x y z : E}
    (hy : (x,y) ∈ s.closedGraph T) (hz : (x,z) ∈ s.closedGraph T) : y = z :=
  Tests.Realizes.closable s.toTests h hy hz

namespace Transport
variable {s} {q q' : Tensor D} {W W' : s.Potential} {U : E →L[ℂ] E}
    (v : s.Transport q q' W W' U)
    {T T' : s.Operator}
include v

theorem adjoint (n : ℕ) (x : E) (b : D) :
    ⟪v.op n x,s.J b⟫_ℂ = ⟪x,s.J (v.right n * v.α.symm b)⟫_ℂ := by
  suffices (fun y => ⟪v.op n y,s.J b⟫_ℂ) =
      (fun y => ⟪y,s.J (v.right n * v.α.symm b)⟫_ℂ) from congrFun this x
  apply s.total.equalizer ((v.op n).continuous.inner continuous_const)
    (continuous_id.inner continuous_const)
  funext a
  change ⟪v.op n (s.J a),s.J b⟫_ℂ = ⟪s.J a,s.J (v.right n * v.α.symm b)⟫_ℂ
  rw [←v.lift,s.pair,s.pair,star_mul,v.sym,v.real,
    mul_comm (v.α (star a)) (v.left n),mul_assoc,
    mul_left_comm (star a) (v.right n),←v.balance,map_mul v.α,v.α.apply_symm_apply]

theorem kinetic (n : ℕ) (a b : D) :
    s.mean (q'.G (star (v.left n * v.α a)) b) =
      s.mean (q.G (star a) (v.right n * v.α.symm b)) := by
  have h : q'.G (v.α (star a)) b = v.α (q.G (star a) (v.α.symm b)) := by
    rw [←v.symbol,v.α.apply_symm_apply]
  rw [star_mul,v.sym,v.real,q'.prod,v.kill_left,mul_zero,h,q.prod_right,
    q.sym (star a) (v.right n),v.kill_right,mul_zero]
  simp only [zero_add,add_zero,v.balance]

theorem exact_cut (h : s.Develops q W T) (h' : s.Develops q' W' T') (n : ℕ) (a : D) :
    T' (s.insertion (v.left n * v.α a)) = v.op n (T (s.insertion a)) := by
  apply s.toTests.ext
  intro b
  rw [Develops.eval s q' W' h',v.kinetic,v.potential,v.adjoint,v.adjoint,
    Develops.eval s q W h]

theorem transport (h : s.Develops q W T) (h' : s.Develops q' W' T')
    {x y : E} (hx : (x,y) ∈ s.closedGraph T) :
    (U x,U y) ∈ s.closedGraph T' := by
  let L (p : E × E) := (U p.1,U p.2)
  have hc : Continuous L := (U.continuous.comp continuous_fst).prodMk
    (U.continuous.comp continuous_snd)
  suffices s.closedGraph T ⊆ L ⁻¹' (s.closedGraph T') from this hx
  apply closure_minimal _ (isClosed_closure.preimage hc)
  rintro _ ⟨⟨z,a,ha⟩,rfl⟩
  subst z
  change (U (s.J a),U (T (s.insertion a))) ∈ s.closedGraph T'
  apply isClosed_closure.mem_of_tendsto ((v.strong _).prodMk_nhds (v.strong _))
  filter_upwards with n
  refine subset_closure ⟨s.insertion (v.left n * v.α a),?_⟩
  exact Prod.ext (v.lift n a) (v.exact_cut h h' n a)

end Transport

/-- Covariance of the actual closed operators, in both directions. -/
theorem covariance {q q' : Tensor D} {W W' : s.Potential} (U : E ≃ₗᵢ[ℂ] E)
    (v : s.Transport q q' W W' U.toLinearIsometry.toContinuousLinearMap)
    (w : s.Transport q' q W' W U.symm.toLinearIsometry.toContinuousLinearMap)
    {T T' : s.Operator} (h : s.Develops q W T) (h' : s.Develops q' W' T')
    (x y : E) :
    (x,y) ∈ s.closedGraph T ↔ (U x,U y) ∈ s.closedGraph T' := by
  refine ⟨v.transport h h',fun hx => ?_⟩
  have e : (U.symm (U x),U.symm (U y)) ∈ s.closedGraph T := w.transport h' h hx
  simpa using e

end Positions
#print axioms Positions.single
#print axioms Positions.Transport.exact_cut
#print axioms Positions.covariance
end ADM.GraphKinematics
