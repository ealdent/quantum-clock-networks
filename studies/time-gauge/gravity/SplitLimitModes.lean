import SplitLimit
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
Decompose the symbol on a finite affine family of fields into a fixed sum
of scalar polynomials times grid-independent stencil expressions. Each
coefficient then converges by the same smooth theorem. No interpolation
estimate is needed.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {σ ι κ : Type} [Fintype σ]

def probe (x : ι → R) (v : σ → ι → R) (z : σ → ℝ) (j : ι) : R :=
  x j + ∑ i, z i • v i j

theorem Expr.probe_decompose (e : Expr ι) (x : ι → R) (v : σ → ι → R) :
    ∃ (I : Type) (S : Finset I) (w : I → MvPolynomial σ ℝ) (c : I → Expr ι),
      ∀ (M : Model R), (∀ f, M.coeff f = f) → ∀ z : σ → ℝ,
        e.value M (probe x v z) = ∑ a ∈ S, MvPolynomial.eval z (w a) • (c a).value M x := by
  induction e with
  | coeff f =>
    refine ⟨Unit, Finset.univ, fun _ => 1, fun _ => .coeff f, ?_⟩
    intro M _ z
    rw [Fintype.sum_unique, map_one, one_smul]
    rfl
  | field j =>
    refine ⟨Option σ, Finset.univ, fun o => o.elim 1 MvPolynomial.X,
      fun o => o.elim (.field j) (fun i => .coeff (v i j)), ?_⟩
    intro M hm z
    simp only [Fintype.sum_option, Option.elim, value, probe, MvPolynomial.eval_X,
      hm, map_one, one_smul]
  | add p q hp hq =>
    obtain ⟨I,S,w,c,h⟩ := hp
    obtain ⟨J,T,u,d,k⟩ := hq
    refine ⟨I ⊕ J, S.disjSum T, Sum.elim w u, Sum.elim c d, ?_⟩
    intro M hm z
    rw [value, h M hm z, k M hm z, Finset.sum_disjSum]
    rfl
  | sub p q hp hq =>
    obtain ⟨I,S,w,c,h⟩ := hp
    obtain ⟨J,T,u,d,k⟩ := hq
    refine ⟨I ⊕ J, S.disjSum T, Sum.elim w (fun a => -u a), Sum.elim c d, ?_⟩
    intro M hm z
    rw [value, h M hm z, k M hm z, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, map_neg, neg_smul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  | mul p q hp hq =>
    obtain ⟨I,S,w,c,h⟩ := hp
    obtain ⟨J,T,u,d,k⟩ := hq
    refine ⟨I × J, S ×ˢ T, fun a => w a.1 * u a.2, fun a => .mul (c a.1) (d a.2), ?_⟩
    intro M hm z
    rw [value, h M hm z, k M hm z, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, value, smul_mul_assoc, mul_smul_comm, smul_smul]
  | step o p hp =>
    obtain ⟨I,S,w,c,h⟩ := hp
    refine ⟨I, S, w, fun a => .step o (c a), ?_⟩
    intro M hm z
    rw [value, h M hm z, map_sum]
    simp only [value, map_smul]

variable [Fintype κ] [DecidableEq κ]

/-- A fixed finite collection of scalar polynomials suffices at every grid
size and in the continuum, with matching limiting coefficients. -/
theorem Tree.probe_decompose (t : Tree κ) (x : κ × Bool → R) (v : σ → κ × Bool → R) :
    ∃ (I : Type) (S : Finset I) (w : I → MvPolynomial σ ℝ) (a : ℕ → I → ℝ) (b : I → ℝ),
      (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) ∧
      (∀ n z, t.grid n (restrict n (probe x v z)) =
        ∑ i ∈ S, a n i * MvPolynomial.eval z (w i)) ∧
      (∀ z, t.continuum (probe x v z) = ∑ i ∈ S, b i * MvPolynomial.eval z (w i)) := by
  obtain ⟨I, S, w, c, h⟩ := t.expansion.probe_decompose x v
  refine ⟨I, S, w, fun n i => (c i).grid n (restrict n x),
    fun i => (c i).functional torusModel x, ?_, ?_, ?_⟩
  · exact fun i => (c i).limit_jets (X := fun _ => x) (fun j => Jets.const (x j))
  · intro n z
    rw [grid_expansion, Expr.grid_restrict, h (lifted n) (fun _ => rfl) z]
    change mean n (gridCoeff n _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    exact congrArg (· * MvPolynomial.eval z (w i)) ((c i).grid_restrict n x).symm
  · intro z
    rw [continuum_expansion, Expr.functional, h torusModel (fun _ => rfl) z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

#print axioms Expr.probe_decompose
#print axioms Tree.probe_decompose

end ADM.SplitLimit
