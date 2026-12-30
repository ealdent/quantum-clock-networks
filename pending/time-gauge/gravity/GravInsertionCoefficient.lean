import GravInsertionScale
import HalfDilationChart

/-! # Recover any chosen variance coefficient by a finite insertion and a common power of the variance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
open Dilation (Weighted WJ logChart logChart_WJ powers_total)
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

theorem coefficient (S : Finset P) (k : ℕ) :
    ∃ d : ℕ, ∃ c : P, ∀ p ∈ S,
      poly (c*p) = (poly p).coeff k • (X^d : ℂ[X]) := by
  obtain ⟨b,hb⟩ := orbit_dual S ((lcoeff ℂ k).comp poly)
  obtain ⟨d,c,hc⟩ := clear S b
  refine ⟨d+k,c,fun p hp => ?_⟩
  apply square_ext
  intro a
  rw [poly_eval,hc p hp a,hb p hp a,hb p hp (-a),LinearMap.comp_apply,
    LinearMap.comp_apply,lcoeff_apply,lcoeff_apply,coeff_rescale,coeff_rescale,Complex.ofReal_neg,
    neg_sq,eval_smul,eval_pow,eval_X,smul_eq_mul,pow_add]
  ring

theorem block (S : Finset P) (k : ℕ) :
    ∃ d : ℕ, ∀ q : ℂ[X], ∃ c : P, ∀ p ∈ S,
      poly (c*p) = (poly p).coeff k • (X^d*q : ℂ[X]) := by
  obtain ⟨d,c,hc⟩ := coefficient S k
  refine ⟨d,fun q => ?_⟩
  obtain ⟨b,hb⟩ := auxiliary S c q
  refine ⟨b,fun p hp => ?_⟩
  rw [hb p hp,hc p hp,mul_smul_comm,mul_comm q]

theorem dense_powers (d : ℕ) :
    DenseRange (fun q : ℂ[X] => WJ (X^d*q)) := by
  let K := LinearMap.range (WJ.comp (LinearMap.mul ℂ ℂ[X] (X^d)))
  have h : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot,← logChart.injective.eq_iff,map_zero]
    apply powers_total d
    intro n
    have he : WJ (X^d * X^n) ∈ K := ⟨X^n,rfl⟩
    rw [pow_add,← logChart_WJ,logChart.inner_map_map]
    exact (K.mem_orthogonal' v).mp hv _ he
  intro v
  change v ∈ closure (K : Set Weighted)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,h,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top
#print axioms coefficient
#print axioms block
#print axioms dense_powers
end ADM.Quantum.HalfFock.Insertion
