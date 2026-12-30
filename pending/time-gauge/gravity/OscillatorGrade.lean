import OscillatorNumber

/-! # Finite orthogonal excitation layers and positivity on all polynomials -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100

open Axis

/-- Every polynomial is a finite linear combination of creation words. -/
@[elab_as_elim] theorem creation_induction {C : P → Prop}
    (const : ∀ z, C (lit z)) (add : ∀ p q, C p → C q → C (p+q))
    (scale : ∀ c : ℂ, ∀ p, C p → C (c • p))
    (step : ∀ f p, C p → C (rise f p)) (p : P) : C p := by
  have e := number_graph 1 p
  generalize number 1 p = u at e
  induction e with
  | const z => exact const z
  | add _ _ ih ik => exact add _ _ ih ik
  | scale c _ ih => exact scale _ _ ih
  | up f _ ih => exact step _ _ ih

inductive Layer : ℕ → P → Prop
  | const (z : ℂ) : Layer 0 (lit z)
  | zero (n : ℕ) : Layer n 0
  | add {n p q} : Layer n p → Layer n q → Layer n (p+q)
  | scale (c : ℂ) {n p} : Layer n p → Layer n (c • p)
  | up (f : R) {n p} : Layer n p → Layer (n+1) (rise f p)

namespace Layer

variable {n m : ℕ} {p q : P}

theorem eigen (h : Layer n p) : number 1 p = (n:ℂ) • p := by
  induction h with
  | const z => rw [number_lit,Nat.cast_zero,zero_smul]
  | zero n => rw [map_zero,smul_zero]
  | add _ _ ih ik => rw [map_add,ih,ik,smul_add]
  | scale c _ ih => rw [map_smul,ih,smul_comm]
  | up f _ ih => rw [number_rise,one_mul,ih,map_smul,Nat.cast_succ,add_smul,one_smul,add_comm]

theorem orthogonal (h : Layer n p) (k : Layer m q) (hne : n ≠ m) : form p q = 0 := by
  have e := number_symmetric 1 p q
  rw [h.eigen,k.eigen,map_smulₛₗ form,LinearMap.smul_apply,map_smul,map_natCast,
    smul_eq_mul,smul_eq_mul] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left (Nat.cast_injective.ne hne)

end Layer

theorem resolution (p : P) :
    ∃ N, ∀ m ≥ N, ∃ x : ℕ → P, (∀ i, Layer i (x i)) ∧ ∑ i ∈ Finset.range m, x i = p := by
  induction p using creation_induction with
  | const z =>
    refine ⟨1,fun m hm => ⟨fun i => if i = 0 then lit z else 0,?_,?_⟩⟩
    · intro i
      dsimp only
      split
      · subst i
        exact .const z
      · exact .zero i
    · simp [show m ≠ 0 by omega]
  | add p q ih ik =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨K,hK⟩ := ik
    refine ⟨max N K,fun m hm => ?_⟩
    obtain ⟨x,hx,ex⟩ := hN m ((le_max_left _ _).trans hm)
    obtain ⟨y,hy,ey⟩ := hK m ((le_max_right _ _).trans hm)
    exact ⟨fun i => x i+y i,fun i => (hx i).add (hy i),by rw [Finset.sum_add_distrib,ex,ey]⟩
  | scale c p ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨N,fun m hm => ?_⟩
    obtain ⟨x,hx,ex⟩ := hN m hm
    exact ⟨fun i => c • x i,fun i => .scale c (hx i),by rw [←Finset.smul_sum,ex]⟩
  | step f p ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨N+1,fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨x,hx,ex⟩ := hN m (by omega)
      refine ⟨fun i => Nat.casesOn i 0 (fun j => rise f (x j)),?_,?_⟩
      · intro i
        cases i with
        | zero => exact .zero 0
        | succ j => exact .up f (hx j)
      · rw [Finset.sum_range_succ']
        change (∑ i ∈ Finset.range m, rise f (x i)) + 0 = _
        rw [add_zero,←map_sum,ex]

theorem decompose (p : P) :
    ∃ (m : ℕ) (x : ℕ → P), (∀ i, Layer i (x i)) ∧ ∑ i ∈ Finset.range m, x i = p := by
  obtain ⟨m,h⟩ := resolution p
  exact ⟨m,h m le_rfl⟩

theorem layer_coefficient {x : ℕ → P} (hx : ∀ i, Layer i (x i)) {m i : ℕ}
    (hi : i ∈ Finset.range m) :
    form (∑ j ∈ Finset.range m, x j) (x i) = form (x i) (x i) := by
  rw [map_sum form,LinearMap.sum_apply]
  exact Finset.sum_eq_single_of_mem i hi (fun j _ hj => (hx j).orthogonal (hx i) hj)

theorem number_expectation {x : ℕ → P} (hx : ∀ i, Layer i (x i)) (m : ℕ) :
    (form (∑ i ∈ Finset.range m, x i) (number 1 (∑ i ∈ Finset.range m, x i))).re =
      ∑ i ∈ Finset.range m, (i:ℝ) * (form (x i) (x i)).re := by
  rw [map_sum (number 1),map_sum (form _),Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hx i).eigen,map_smul,layer_coefficient hx hi,smul_eq_mul,
    ←Complex.ofReal_natCast,Complex.re_ofReal_mul]

theorem number_positive (p : P) : 0 ≤ (form p (number 1 p)).re := by
  obtain ⟨m,x,hx,rfl⟩ := decompose p
  rw [number_expectation hx]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (form_nonneg _)

theorem ground_kernel {p : P} (h : number 1 p = 0) : ∃ z, p = lit z := by
  have hp (f : R) : d f p = 0 := by
    have e := number_positive (d f p)
    rw [number_down,h,map_zero,zero_sub,one_mul,map_neg,Complex.neg_re] at e
    by_contra hn
    linarith [form_pos hn]
  suffices he : ∀ x, p.val x = p.val 0 from ⟨_,HalfFock.ext he⟩
  intro x
  have h0 (t : ℝ) : HasDerivAt (fun t : ℝ => p.val (0+t • x)) 0 t := by
    have e := deriv x 0 p t
    rw [hp] at e
    exact e
  have e := is_const_of_deriv_eq_zero (fun t => (h0 t).differentiableAt)
    (fun t => (h0 t).deriv) 1 0
  simpa using e

#print axioms creation_induction
#print axioms decompose
#print axioms number_expectation
#print axioms number_positive
#print axioms ground_kernel
end ADM.Quantum.HalfFock.Oscillator
