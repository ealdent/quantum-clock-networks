import GravFiniteAction
import GravJoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Simultaneously approximating two output vectors from a weak limit of physical actions -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

abbrev Pair := WithLp 2 (Space × Space)
def pairMap := WithLp.prodContinuousLinearEquiv 2 ℂ Space Space

def liftPoly : ℂ[X] →ₗ[ℂ] Bivariate :=
  (mapAlgHom (Algebra.ofId ℂ ℂ[X])).toLinearMap

theorem liftPoly_apply (q : ℂ[X]) : liftPoly q = gravityOnly q := rfl

def two (p : Bivariate) : ℂ[X] →ₗ[ℂ] Pair :=
  pairMap.symm.toLinearMap.comp ((J.comp liftPoly).prod
    (J.comp ((LinearMap.mul ℂ Bivariate p).comp liftPoly)))

theorem two_pair (p : Bivariate) (q : ℂ[X]) :
    pairMap (two p q) = (J (gravityOnly q), J (gravityOnly q * p)) := by
  rw [mul_comm (gravityOnly q) p]
  exact pairMap.apply_symm_apply (J (gravityOnly q),J (p * gravityOnly q))

/-- Weak convergence here means all physical matrix elements on the
polynomial inputs. No bound on the norms along the net is assumed. -/
def Limit (u : Interaction) (r : Critical u) {ι : Type*} (l : Filter ι)
    (A : ι → Operator u) (V : Bivariate → Space) : Prop :=
  (∀ i, Built u r (A i) ∧ respects u r (A i)) ∧
  ∀ p : Bivariate, ∀ v : Space,
    Tendsto (fun i => ⟪packet u r (A i (canonical u p)),v⟫_ℂ)
      l (𝓝 ⟪V p,v⟫_ℂ)

variable {u : Interaction} {r : Critical u} {ι : Type*} {l : Filter ι} [l.NeBot]
  {A : ι → Operator u} {V : Bivariate → Space}

theorem Limit.columns (h : Limit u r l A V) (p : Bivariate) :
    pairMap.symm (V 1,V p) ∈ (LinearMap.range (two p)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro v hv
  have E (i : ι) : ⟪packet u r (A i (canonical u 1)),v.ofLp.1⟫_ℂ +
      ⟪packet u r (A i (canonical u p)),v.ofLp.2⟫_ℂ = 0 := by
    have e := (Submodule.mem_orthogonal _ _).mp hv _ (LinearMap.mem_range_self
      (two p) (action u r (A i)))
    rw [WithLp.prod_inner_apply] at e
    change ⟪(pairMap (two p (action u r (A i)))).1,v.ofLp.1⟫_ℂ +
      ⟪(pairMap (two p (action u r (A i)))).2,v.ofLp.2⟫_ℂ = 0 at e
    rw [two_pair] at e
    simp only [packet_apply,acts_by u r (h.1 i).1 (h.1 i).2,universal_canonical,mul_one]
    exact e
  exact tendsto_nhds_unique ((h.2 1 v.ofLp.1).add (h.2 p v.ofLp.2))
    (tendsto_const_nhds.congr (fun i => (E i).symm))

theorem Limit.approx (h : Limit u r l A V) (p : Bivariate) :
    ∃ q : ℕ → ℂ[X], Tendsto (fun n => J (gravityOnly (q n))) atTop (𝓝 (V 1)) ∧
      Tendsto (fun n => J (gravityOnly (q n) * p)) atTop (𝓝 (V p)) := by
  have e := h.columns p
  change pairMap.symm (V 1,V p) ∈ (↑(LinearMap.range (two p)).topologicalClosure : Set Pair) at e
  rw [Submodule.topologicalClosure_coe] at e
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp e
  choose q eq using (show ∀ n, ∃ q, two p q = f n from hf)
  have t := (pairMap.continuous.tendsto _).comp hlim
  rw [pairMap.apply_symm_apply] at t
  have eq' : pairMap ∘ f = fun n => (J (gravityOnly (q n)), J (gravityOnly (q n)*p)) := by
    funext n
    rw [Function.comp_apply,← eq n,two_pair]
  rw [eq'] at t
  exact ⟨q,(continuous_fst.tendsto _).comp t,(continuous_snd.tendsto _).comp t⟩
#print axioms liftPoly_apply
#print axioms two_pair
#print axioms Limit.columns
#print axioms Limit.approx
end ADM.Quantum.GravJoint.Local
