import SplitWickDomainData
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Recover the exact all-creation trace term from the real ADM symbol -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open MvPolynomial (X aeval)
abbrev Coeff := Frequency →₀ ℝ

def packet : Coeff →ₗ[ℝ] R := Finsupp.linearCombination ℝ wave

theorem packet_on {T : Finset Frequency} {h : Coeff} (ht : h.support ⊆ T) :
    (∑ k : T, h k • wave k) = packet h := by
  rw [packet,Finsupp.linearCombination_apply,Finsupp.sum]
  refine (Finset.sum_attach T (fun k => h k • wave k)).trans (Finset.sum_subset ht ?_).symm
  intro k _ hk
  rw [Finsupp.notMem_support_iff.mp hk,zero_smul]

def traceField (T : Finset Frequency) (h : Coeff) (r : ℝ) : RealFields T :=
  fun a => if a.2.1.1 = a.2.1.2 then (if a.2.2 then r else 1) * h a.1 else 0

variable {f : R} {T : Finset Frequency} {P : Input T} {h : Coeff}

theorem trace_raw (ht : h.support ⊆ T) (r : ℝ) (b : Bool) :
    raw (config T (traceField T h r)) b =
      diagField ((if b then r else 1) • packet h) := by
  funext i j
  by_cases he : i = j
  · subst j
    simp only [raw,config,traceField,if_true,diagField,←packet_on ht,Finset.smul_sum,smul_smul]
  · simp [raw,config,traceField,diagField,he]

private theorem diagonal (u : R) : project (diagField u) = diagField u := by
  apply project_eq
  intro i j
  simp [diagField,eq_comm]

theorem real_trace (hp : Represents f P) (ht : h.support ⊆ T) (r : ℝ) :
    realValue (traceField T h r) (topTen P) =
      -1152 * (avg (f * packet h ^ 10) : ℂ) * (r:ℂ)^2 := by
  rw [hp.leading,val_kinetic,metric,momentum,trace_raw ht,trace_raw ht,diagonal,diagonal,
    diagonal_kinetic]
  have he : (packet h)^8 * (r • packet h)^2 = (r^2) • (packet h)^10 := by
    rw [smul_pow,mul_smul_comm,←pow_add]
  simp only [Bool.false_eq_true,if_false,if_true,one_smul,he,mul_smul_comm,map_smul,smul_eq_mul]
  push_cast
  ring

theorem eval_comp {σ τ : Type} (y : τ → ℂ) (z : σ → MvPolynomial τ ℂ)
    (Q : MvPolynomial σ ℂ) :
    MvPolynomial.eval y (aeval z Q) = MvPolynomial.eval (fun i => MvPolynomial.eval y (z i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.algHom_C,MvPolynomial.algebraMap_eq,MvPolynomial.eval_C,MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i ih => rw [map_mul,map_mul,map_mul,ih,MvPolynomial.aeval_X,MvPolynomial.eval_X]

private def traceLine (T : Finset Frequency) (h : Coeff) (a : Label (↥T) Slot) :
    MvPolynomial Unit ℂ :=
  if a.2.1.1 = a.2.1.2 then
    (if a.2.2 then X () else 1) * MvPolynomial.C (h a.1:ℂ) else 0

private theorem line_value (h : Coeff) (T : Finset Frequency) (r : ℝ) (a : Label (↥T) Slot) :
    MvPolynomial.eval (fun _ => (r:ℂ)) (traceLine T h a) = (traceField T h r a:ℂ) := by
  simp only [traceLine,traceField]
  split_ifs <;> simp

private theorem complex_trace (hp : Represents f P) (ht : h.support ⊆ T) :
    aeval (traceLine T h) (topTen P) =
      MvPolynomial.C (-1152 * (avg (f * packet h ^ 10):ℂ)) * X ()^2 := by
  apply real_ext
  intro x
  have he : (fun i => (x i:ℂ)) = fun _ => (x ():ℂ) := by funext i; cases i; rfl
  rw [realValue,realValue,he,eval_comp]
  simp only [line_value,map_mul,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X]
  exact real_trace hp ht _

def probe (h : Coeff) : Mode ⊕ Mode → ℂ
  | .inl (k,(i,j)) => if i=j then (h k:ℂ) / Cube.scale else 0
  | .inr _ => 0

private theorem probe_slot (h : Coeff) (a : Label (↥T) Slot) :
    MvPolynomial.eval (probe h) (symbol Cube.scale ((a.1:Frequency),a.2)) =
      MvPolynomial.eval (fun _ => Complex.I) (traceLine T h a) := by
  have hs : (Cube.scale:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)).ne'
  rcases a with ⟨k,⟨i,j⟩,(_|_)⟩ <;>
    by_cases he : i=j <;>
      simp [symbol,probe,mode,raiseCoeff,lowerCoeff,traceLine,he,MvPolynomial.smul_eq_C_mul] <;>
      field_simp

/-- The top-degree Wick polynomial on trace creation labels is the
tenth moment of the wave packet weighted by the actual lapse. -/
theorem leading_trace (hp : Represents f P) (ht : h.support ⊆ T) :
    MvPolynomial.eval (probe h) (topTen (substitute Cube.scale T P)) =
      1152 * (avg (f * packet h ^ 10) : ℂ) := by
  rw [substitute_top,substitute,eval_comp]
  have he := congrArg (MvPolynomial.eval (fun _ => Complex.I)) (complex_trace hp ht)
  simp only [eval_comp,map_mul,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X,Complex.I_sq] at he
  simp only [probe_slot]
  rw [he]
  ring

#print axioms packet_on
#print axioms trace_raw
#print axioms real_trace
#print axioms eval_comp
#print axioms leading_trace
end ADM.SplitWick.Domain
