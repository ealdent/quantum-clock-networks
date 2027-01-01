import JetStatesWeak
import HalfFockBase
import HalfInterpolate

/-! # Scalar gradient profiles separate all cylinder polynomials -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open HJ HalfFock Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 212000
set_option maxHeartbeats 920000

theorem probe_limit (p : P) (h : R) :
    Tendsto (fun k => p.val (gradientEnergy (carrier h k))) atTop (𝓝 (p.val (h*h))) := by
  induction p using polys_induction with
  | constant z => exact tendsto_const_nhds
  | add p q ih ik => exact ih.add ik
  | step f p ih => exact (Oscillation.cast_tendsto (weak_energy f h)).mul ih

private theorem square {f : R} (h : Half.Positive f) : ∃ a, f = a*a := by
  let a : R := ⟨fun x => Real.sqrt (eval x f),
    (smooth f).sqrt (fun x => (h x).ne'),fun i x => congrArg Real.sqrt (periodic f i x)⟩
  refine ⟨a,eval_ext (fun x => ?_)⟩
  rw [map_mul,← pow_two]
  exact (Real.sq_sqrt (h x).le).symm

open Polynomial in
private theorem along (p : P) (a b : R) :
    ∃ q : ℂ[X], ∀ t : ℝ, q.eval (t:ℂ) = p.val (a+t • b) := by
  induction p using polys_induction with
  | constant c => exact ⟨C c,fun _ => eval_C⟩
  | add p q ih ik =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ik
    exact ⟨x+y,fun t => by rw [eval_add,hx,hy]; rfl⟩
  | step f p ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨(C (B f a) + X * C (B f b))*x,fun t => ?_⟩
    change _ = B f (a+t • b) * p.val (a+t • b)
    rw [eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C,hx,B_add,B_smul]

theorem positive_ext {p q : P} (h : ∀ a : R, Half.Positive a → p.val a = q.val a) : p = q := by
  apply HalfFock.ext
  intro f
  let u := (1/4:ℝ) • f
  let a := Half.bump u
  let b := Half.bump (-u)
  have e : f = a + (-1:ℝ) • b := by
    apply eval_ext
    intro x
    simp only [a,b,Half.bump,u,map_add,map_smul,map_neg,map_pow,map_one,smul_eq_mul]
    ring
  obtain ⟨x,hx⟩ := along p a b
  obtain ⟨y,hy⟩ := along q a b
  have H : x = y := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    change x.eval _ = y.eval _
    rw [hx,hy]
    exact h _ (Half.positive_ray (Half.bump_pos u) (Half.bump_pos (-u)) ht)
  rw [e,← hx,← hy,H]

theorem energy_ext {p q : P}
    (h : ∀ f : R, p.val (gradientEnergy f) = q.val (gradientEnergy f)) : p = q := by
  apply positive_ext
  intro a ha
  obtain ⟨b,rfl⟩ := square ha
  exact tendsto_nhds_unique (probe_limit p b)
    ((probe_limit q b).congr' (Eventually.of_forall fun k => (h (carrier b k)).symm))

#print axioms probe_limit
#print axioms positive_ext
#print axioms energy_ext
end ADM.Quantum.JetStates
