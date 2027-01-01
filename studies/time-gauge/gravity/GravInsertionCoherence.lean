import GravInsertionWords
import GravConditional

/-! # Coherent gravitational references lie outside even unbounded limits of incoming words -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
open Conditional (coherent coherent_ae reference reference_apply ray ray_ae phase)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space}

def Before (u : Interaction) (r : Critical u) {ι : Type*} (l : Filter ι)
    (A : ι → Operator u) (V : Bivariate → Space) :=
  (∀ i, Built u r (A i)) ∧
    ∀ p : Test u, Weak l (fun i => packet u r (A i p)) (V (universal u r p))

variable {A : ι → Operator u}

omit [l.NeBot] in
theorem Before.reduce (h : Before u r l A V) :
    ∃ b : ι → Test u, (∀ i, Represents u r (A i) (b i)) ∧ Incoming u r l b V := by
  choose b hb using (fun i => effective u r (h.1 i))
  refine ⟨b,hb,fun p => ?_⟩
  have e (i : ι) : packet u r (multiply u (b i) p) = packet u r (A i p) :=
    congrArg J (hb i p).symm
  simp only [e]
  exact h.2 p

theorem Before.cost {s : ℝ} (hs : s ≠ 0)
    (h : Before u r l A (fun p => Rate.evolve s (J p)))
    (hc : ∀ i, Represents u r (A i) (c i)) :
    Tendsto (fun i => budget u r (c i)) l atTop := by
  obtain ⟨b,hb,k⟩ := h.reduce
  exact (dilation_cost hs k).congr (fun i => budget_unique u r (hb i) (hc i))

theorem nonzero_overlap (a : ℝ) : ⟪ray a,WJ 1⟫_ℂ ≠ 0 := by
  have e : ray 0 = WJ 1 := Conditional.rotate_zero _
  rw [← e,Conditional.overlap]
  apply inv_ne_zero
  intro h
  have k := congrArg Complex.re h
  simp at k

theorem no_constant (x y : ℂ) (h : ∀ᵐ w : ℝ ∂μ, y = x * w) : x = 0 := by
  have k : C y = C x * (X:ℂ[X]) := by
    apply WJ_inj
    apply Lp.ext
    filter_upwards [WJ_ae (C y),WJ_ae (C x * X),h] with w a b d
    rw [a,b,eval_C,eval_mul,eval_C,eval_X,d]
  have e := congrArg (fun p : ℂ[X] => p.coeff 1) k
  simpa using e.symm

theorem coherent_graph (a : ℝ) :
    ¬ Rate.thetaGraph (coherent a (J 1)) (coherent a (J X)) := by
  intro h
  have h₁ := independent 1
  have h₂ := independent X
  rw [gravityOnly,Polynomial.map_one] at h₁
  rw [gravityOnly,map_X] at h₂
  have z : ∀ᵐ w : ℝ ∂μ,
      (reference a (WJ X)) w = (w:ℂ) * (reference a (WJ 1)) w := by
    obtain ⟨t,ht,k,e,p,q⟩ := (h.and ((coherent_ae a (J 1)).and
      ((coherent_ae a (J X)).and (h₁.and h₂)))).exists
    simpa only [k,e,p,q] using ht
  rw [reference_apply,reference_apply] at z
  apply nonzero_overlap a
  apply no_constant _ ⟪ray a,WJ X⟫_ℂ
  filter_upwards [z,Lp.coeFn_smul ⟪ray a,WJ X⟫_ℂ (ray a),
    Lp.coeFn_smul ⟪ray a,WJ 1⟫_ℂ (ray a),ray_ae a] with w g d f e
  rw [d,f,Pi.smul_apply,Pi.smul_apply,e,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,mul_comm (w:ℂ)] at g
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) g

theorem no_coherent (a : ℝ) :
    ¬ Before u r l A (fun p => coherent a (J p)) := by
  intro h
  obtain ⟨_,_,k⟩ := h.reduce
  have e := k.theta 1
  rw [mul_one] at e
  apply coherent_graph a
  filter_upwards [e] with t ht
  filter_upwards [ht] with w hw
  exact hw.trans (mul_comm _ _)
#print axioms Before.reduce
#print axioms Before.cost
#print axioms nonzero_overlap
#print axioms no_constant
#print axioms coherent_graph
#print axioms no_coherent
end ADM.Quantum.GravJoint.Local
