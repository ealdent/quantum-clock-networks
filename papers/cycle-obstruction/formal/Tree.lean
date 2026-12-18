import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Tree modes and the local phase correction

An oriented labelling of a genuine `SimpleGraph.IsTree`. No path,
unique-flow assumption or phase calibration is supplied. We prove the
zero-or-one signed cut formula for the unique harmonic flow, the
factorization of the sum over compatible matrix entries for arbitrary finite
edge alphabets, and the simultaneous correction of linear byproduct phases.
The index set E represents the edges in an arbitrary chosen orientation.

This file does not formalize the general channel trace-norm theorem.
-/

noncomputable section
open scoped BigOperators Classical
open SimpleGraph
namespace Relational

/-- Each undirected edge occurs once, with chosen positive and negative ends. -/
structure Tree (V E : Type*) where
  g : SimpleGraph V
  tree : g.IsTree
  pos : E → V
  neg : E → V
  adj : ∀ e, g.Adj (pos e) (neg e)
  unique : Function.Injective (fun e => s(pos e, neg e))
  covers : ∀ u v, g.Adj u v → ∃ e, s(pos e, neg e) = s(u,v)

namespace Tree

variable {V E : Type*} (T : Tree V E)

/-- The side containing the positive end after removing just this edge. -/
def side (e : E) (x : V) : Prop :=
  (T.g \ fromEdgeSet {s(T.pos e, T.neg e)}).Reachable (T.pos e) x

theorem pos_side (e : E) : T.side e (T.pos e) := Reachable.refl _

theorem neg_not_side (e : E) : ¬ T.side e (T.neg e) :=
  (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp T.tree.IsAcyclic (T.adj e))).2

theorem other_edge {e f : E} (h : f ≠ e) :
    T.side e (T.pos f) ↔ T.side e (T.neg f) := by
  have hh : (T.g \ fromEdgeSet {s(T.pos e,T.neg e)}).Adj (T.pos f) (T.neg f) := by
    refine ⟨T.adj f, fun hf => h (T.unique ?_)⟩
    exact hf.1
  exact ⟨fun hx => hx.trans hh.reachable, fun hx => hx.trans hh.reachable.symm⟩

variable {A : Type*} [AddCommGroup A]

def grad (a : V → A) (e : E) : A := a (T.pos e) - a (T.neg e)

theorem vertex_const (p : V → A) (h : ∀ e, T.grad p e = 0) (u v : V) :
    p u = p v := by
  have step : ∀ x y, T.g.Adj x y → p x = p y := by
    intro x y adj
    obtain ⟨e, he⟩ := T.covers x y adj
    have hp : p (T.pos e) = p (T.neg e) := sub_eq_zero.mp (h e)
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hp
    · exact hp.symm
  obtain ⟨w⟩ := T.tree.isConnected u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (step _ _ h).trans ih

variable [Fintype E]

/-- Explicit additive vertex corrections. May be specialized to phases modulo 2π. -/
def liftPhase (b : E → A) (x : V) : A := ∑ e, if T.side e x then b e else 0

theorem grad_lift (b : E → A) (f : E) : T.grad (T.liftPhase b) f = b f := by
  unfold grad liftPhase
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f]
  · simp [T.pos_side f, T.neg_not_side f]
  · intro e _ hef
    rw [T.other_edge (Ne.symm hef), sub_self]
  · simp

theorem lift_grad (p : V → A) (x y : V) :
    T.liftPhase (T.grad p) x - T.liftPhase (T.grad p) y = p x - p y := by
  have h : ∀ e, T.grad (T.liftPhase (T.grad p) - p) e = 0 := by
    intro e
    have he := T.grad_lift (T.grad p) e
    unfold grad at *
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm, he, sub_self]
  have hh := T.vertex_const _ h x y
  simp only [Pi.sub_apply] at hh
  rw [← sub_eq_zero, sub_sub_sub_comm, hh, sub_self]

/-- Signed k-unit path. The support is exactly the edges separating a and b if k ≠ 0. -/
def path (a b : V) (k : ℤ) (e : E) : ℤ :=
  k * ((if T.side e a then 1 else 0) - (if T.side e b then 1 else 0))

def IsFlow (a b : V) (k : ℤ) (f : E → ℤ) : Prop :=
  ∀ p : V → ℤ, ∑ e, f e * T.grad p e = k * (p a - p b)

theorem path_flow (a b : V) (k : ℤ) : T.IsFlow a b k (T.path a b k) := by
  intro p
  conv_rhs => rw [← T.lift_grad p a b]
  unfold liftPhase path
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : T.side e a <;> by_cases hb : T.side e b <;>
    simp [ha,hb]

theorem flow_iff (a b : V) (k : ℤ) (f : E → ℤ) :
    T.IsFlow a b k f ↔ f = T.path a b k := by
  constructor
  · intro h
    funext e
    let z : E → ℤ := fun j => if j = e then 1 else 0
    have h1 := h (T.liftPhase z)
    have h2 := T.path_flow a b k (T.liftPhase z)
    have h3 := h1.trans h2.symm
    simpa [grad_lift, z] using h3
  · rintro rfl
    exact T.path_flow a b k

/-- If all vertex totals agree then edge occupations agree, even without a positivity assumption. -/
theorem injective_totals (n m : E → ℤ)
    (same : ∀ p : V → ℤ, ∑ e, n e * T.grad p e = ∑ e, m e * T.grad p e) : n = m := by
  funext e
  simpa [grad_lift] using same (T.liftPhase (fun j => if j = e then (1:ℤ) else 0))

/-- The byproduct for *any* occupation vector vanishes after the same correction. -/
theorem cancel_phase (b : E → A) (n : E → ℤ) :
    (∑ e, n e • b e) - (∑ e, n e • T.grad (T.liftPhase b) e) = 0 := by
  simp only [grad_lift, sub_self]

variable {I : E → Type*} [∀ e, Fintype (I e)] {R : Type*} [CommSemiring R]
  (gap : ∀ e, I e → ℤ) (w : ∀ e, I e → R)

/-- A link can have multiple local labels for one gap (e.g. matrix entries). -/
def link (e : E) (k : ℤ) : R := ∑ j, if gap e j = k then w e j else 0

/-- Sum over all products whose occupation differences induce the prescribed mode. -/
def coefficient (a b : V) (k : ℤ) : R :=
  ∑ x : ∀ e, I e, if T.IsFlow a b k (fun e => gap e (x e))
    then ∏ e, w e (x e) else 0

theorem factor (a b : V) (k : ℤ) :
    T.coefficient gap w a b k = ∏ e, link gap w e (T.path a b k e) := by
  unfold coefficient link
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [flow_iff]
  by_cases h : (fun e => gap e (x e)) = T.path a b k
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun e _ => (if_pos (congrFun h e)).symm
  · rw [if_neg h]
    have h' : ∃ e, gap e (x e) ≠ T.path a b k e := by
      by_contra! all
      exact h (funext all)
    obtain ⟨e,he⟩ := h'
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

/-- With normalized symmetric link spectra only the path contributes. -/
theorem path_product (a b : V) (k : ℤ)
    (zero : ∀ e, link gap w e 0 = 1)
    (sym : ∀ e, link gap w e (-k) = link gap w e k) :
    T.coefficient gap w a b k =
      ∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)), link gap w e k := by
  rw [factor, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases ha : T.side e a <;> by_cases hb : T.side e b <;>
    simp [path,ha,hb,zero,sym]


/-- The charge change at x from the signed transfers on all edges. -/
def net (f : E → ℤ) (x : V) : ℤ :=
  ∑ e, ((if T.pos e = x then f e else 0) - (if T.neg e = x then f e else 0))

theorem pairing [Fintype V] (f : E → ℤ) (p : V → ℤ) :
    ∑ x, T.net f x * p x = ∑ e, f e * T.grad p e := by
  unfold net
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_mul,ite_mul,Finset.sum_sub_distrib,grad,mul_sub]

/-- Link IsFlow's dual form to the incidence equation Bf = k(e_a-e_b). -/
theorem flow_balance [Fintype V] (a b : V) (k : ℤ) (f : E → ℤ) :
    T.IsFlow a b k f ↔ ∀ x, T.net f x =
      (if a = x then k else 0) - (if b = x then k else 0) := by
  constructor
  · intro h x
    have ht := h (fun y => if y = x then 1 else 0)
    rw [← pairing] at ht
    simpa [mul_ite,mul_sub] using ht
  · intro h p
    rw [← pairing]
    simp [h,sub_mul,ite_mul,Finset.sum_sub_distrib,mul_sub]

theorem path_unique [Fintype V] (a b : V) (k : ℤ) :
    ∃! f : E → ℤ, ∀ x, T.net f x =
      (if a = x then k else 0) - (if b = x then k else 0) := by
  exact ⟨T.path a b k, (T.flow_balance ..).mp (T.path_flow a b k),
    fun f hf => (T.flow_iff ..).mp ((T.flow_balance ..).mpr hf)⟩

/-- A corrected pair of ket/bra configurations sees zero residual phase. -/
theorem cancel_pair [Fintype V] (b : E → ℤ) (n m : E → ℤ) :
    ∑ e, (n e - m e) * b e =
    ∑ v, T.net (n - m) v * T.liftPhase b v := by
  rw [pairing]
  simp [grad_lift]

/-- Upper bound for any bounded matrix-element response supported on the requested
mode. A covariant channel acting on the observable with norm at most one is one
source of such a response. The reduction to these hypotheses is external. -/
theorem response_le (z : ∀ e, I e → ℂ) (a b : V) (k : ℤ)
    (D : (∀ e, I e) → ℂ)
    (hd : ∀ x, ‖D x‖ ≤ 1)
    (hs : ∀ x, ¬ T.IsFlow a b k (fun e => gap e (x e)) → D x = 0) :
    ‖∑ x : ∀ e, I e, D x * ∏ e, z e (x e)‖ ≤
      T.coefficient gap (fun e j => ‖z e j‖) a b k := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  by_cases h : T.IsFlow a b k (fun e => gap e (x e))
  · rw [if_pos h, norm_mul, norm_prod]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hd x)
  · rw [if_neg h, hs x h, zero_mul, norm_zero]

variable (q : ∀ e, I e → ℤ) (r : ∀ e, I e → I e → ℂ)

def charge (e : E) (p : I e × I e) : ℤ := q e p.1 - q e p.2
def mag (e : E) (p : I e × I e) : ℝ := ‖r e p.1 p.2‖

omit [Fintype E] in
theorem link_zero (hq : ∀ e, Function.Injective (q e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (e : E) :
    link (charge q) (mag r) e 0 = 1 := by
  unfold link
  rw [Fintype.sum_prod_type]
  simpa [charge,mag,sub_eq_zero,(hq e).eq_iff] using hn e

omit [Fintype E] in
theorem link_even (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖) (e : E) (k : ℤ) :
    link (charge q) (mag r) e (-k) = link (charge q) (mag r) e k := by
  unfold link
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro ij
  rcases ij with ⟨i,j⟩
  have h : q e i - q e j = -k ↔ q e j - q e i = k := by omega
  simp only [charge, mag, Equiv.prodComm_apply, h, hr e i j]
  rfl

/-- All harmonics, both orientations, any finite local dimensions. Includes
nonnegative dephased links. On the right, terms outside the path are removed. -/
theorem matrix_path_product (hq : ∀ e, Function.Injective (q e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (a b : V) (k : ℤ) :
    T.coefficient (charge q) (mag r) a b k =
      ∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)),
        link (charge q) (mag r) e k := by
  exact T.path_product _ _ a b k (link_zero q r hq hn)
    (fun e => link_even q r hr e k)

/-- Converse on complex input entries after reduction to a bounded response. -/
theorem matrix_path_bound (hq : ∀ e, Function.Injective (q e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (a b : V) (k : ℤ) (D : (∀ e, I e × I e) → ℂ)
    (hd : ∀ x, ‖D x‖ ≤ 1)
    (hs : ∀ x, ¬ T.IsFlow a b k (fun e => charge q e (x e)) → D x = 0) :
    ‖∑ x : ∀ e, I e × I e, D x * ∏ e, r e (x e).1 (x e).2‖ ≤
      ∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)),
        link (charge q) (mag r) e k := by
  rw [← T.matrix_path_product q r hq hn hr a b k]
  exact T.response_le (charge q) (fun e p => r e p.1 p.2) a b k D hd hs


/-- Total excitation at each vertex, with n at the positive end and D−n at
the negative end. The equation below uses additive phases, for example real
angles, residue classes mod d, or the additive circle. -/
def total (D n : E → ℤ) (x : V) : ℤ :=
  ∑ e, ((if T.pos e = x then n e else 0) + (if T.neg e = x then D e - n e else 0))

theorem total_pairing [Fintype V] (D n : E → ℤ) (p : V → A) :
    ∑ x, T.total D n x • p x =
      ∑ e, (n e • p (T.pos e) + (D e - n e) • p (T.neg e)) := by
  unfold total
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [add_smul,ite_smul,Finset.sum_add_distrib]

/-- Full occupation-level byproduct cancellation, including constant terms. -/
theorem full_correction [Fintype V] (D n : E → ℤ) (u v : E → A) :
    let p := T.liftPhase (u-v)
    (∑ e, (n e • u e + (D e - n e) • v e)) -
      (∑ x, T.total D n x • p x) =
    ∑ e, D e • (v e - p (T.neg e)) := by
  intro p
  rw [total_pairing, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h : p (T.pos e) - p (T.neg e) = u e - v e := T.grad_lift (u - v) e
  rw [sub_eq_iff_eq_add.mp h, sub_smul, sub_smul, smul_add, smul_sub, smul_sub]
  abel

end Tree

/-! ## Discrete Fourier outcomes of a local compression -/
namespace Relay

open ComplexConjugate

variable {d : ℕ}

def angle (i : Fin d) : ℝ := 2 * Real.pi * i.val / (d : ℝ)
def root (i : Fin d) : ℂ := Complex.exp ((angle i : ℂ) * Complex.I)

theorem angle_bounds (i : Fin d) : 0 ≤ angle i ∧ angle i < 2 * Real.pi := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  unfold angle
  constructor
  · exact div_nonneg (mul_nonneg (by linarith [Real.pi_pos]) (Nat.cast_nonneg _)) hd.le
  · exact (div_lt_iff₀ hd).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.isLt)
      (by linarith [Real.pi_pos]))

theorem root_injective : Function.Injective (root (d := d)) := by
  intro i j h
  have hx : Complex.exp (((angle i - angle j : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    exact div_eq_one_iff_eq (Complex.exp_ne_zero _ ) |>.mpr h
  have he : Real.cos (angle i - angle j) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, hx, Complex.one_re]
  obtain ⟨il,ir⟩ := angle_bounds i
  obtain ⟨jl,jr⟩ := angle_bounds j
  have hh := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*Real.pi) < angle i-angle j)
    (by linarith)).mp he
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  have h0 := (div_left_inj' hd.ne').mp (sub_eq_zero.mp hh)
  have hij : (i.val : ℝ) = (j.val : ℝ) :=
    mul_left_cancel₀ (by linarith [Real.pi_pos] : (2:ℝ)*Real.pi ≠ 0) h0
  exact Fin.val_injective (Nat.cast_inj.mp hij)

theorem root_period (i : Fin d) : root i ^ d = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hh : (d : ℝ) * angle i = 2 * Real.pi * i.val := mul_div_cancel₀ _ hd.ne'
  rw [root, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
     ← Complex.ofReal_mul, hh, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
     Complex.ofReal_natCast, mul_comm _ (i.val:ℂ), mul_assoc, Complex.exp_nat_mul,
     Complex.exp_two_pi_mul_I, one_pow]

theorem root_unit (i : Fin d) : conj (root i) * root i = 1 := by
  simp [Complex.conj_mul',root,Complex.norm_exp_ofReal_mul_I]

/-- Fourier column overlaps, no omitted orthogonality hypothesis. -/
theorem orthogonality (i j : Fin d) :
    ∑ t : Fin d, conj (root i ^ t.val) * root j ^ t.val =
    (if i = j then (d : ℂ) else 0) := by
  simp only [map_pow, ← mul_pow]
  by_cases h : i = j
  · subst j
    simp [root_unit]
  · rw [if_neg h]
    let z := conj (root i) * root j
    have hz : z ≠ 1 := by
      intro eq
      have hn : conj (root i) ≠ 0 := by
        intro iszero
        simpa [iszero] using root_unit i
      exact h (root_injective (mul_left_cancel₀ hn ((root_unit i).trans eq.symm)))
    have hp : z ^ d = 1 := by
      rw [show z = _ from rfl, mul_pow, ← map_pow, root_period, root_period, map_one, one_mul]
    have hf := geom_sum_mul z d
    rw [hp, sub_self] at hf
    rw [Fin.sum_univ_eq_sum_range (fun n => z^n)]
    exact (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hz)


theorem swap_pow (x t : Fin d) : root x ^ t.val = root t ^ x.val := by
  unfold root
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have h : (t.val : ℝ) * angle x = x.val * angle t := by
    unfold angle
    rw [← mul_div_assoc, ← mul_div_assoc]
    congr 1
    ac_rfl
  rw [h]

variable {J : Type*} [Fintype J]

/-- J indexes all inputs at a relay except a single reference port. -/
abbrev Input (J : Type*) (d : ℕ) := Fin d × (J → Fin d)

def total (x : Input J d) : ℕ := x.1.val + ∑ i, (x.2 i).val

/-- Unnormalized nonzero coefficient for a register merge.
The output basis state is indexed by total x. -/
def amplitude (t : J → Fin d) (x : Input J d) :=
  ∏ i, root (t i) ^ (x.2 i).val

theorem full_sum (x y : Input J d) :
    ∑ t : J → Fin d, conj (amplitude t x) * amplitude t y =
    if x.2 = y.2 then (Fintype.card (J → Fin d) : ℂ) else 0 := by
  unfold amplitude
  simp only [map_prod, ← Finset.prod_mul_distrib]
  have h (i : J) (t : Fin d) :
      conj (root t ^ (x.2 i).val) * root t ^ (y.2 i).val =
      conj (root (x.2 i) ^ t.val) * root (y.2 i) ^ t.val := by
    rw [swap_pow t (x.2 i), swap_pow t (y.2 i)]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (i : J) (t : Fin d) =>
    conj (root (x.2 i) ^ t.val) * root (y.2 i) ^ t.val)]
  simp_rw [orthogonality]
  by_cases he : x.2 = y.2
  · simp [he]
  · rw [if_neg he]
    have hv : ∃ i, x.2 i ≠ y.2 i := by
      by_contra! hne
      exact he (funext hne)
    obtain ⟨i,hi⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Matrix entries of the sum of K†K are delta times the number of outcomes.
Dividing each amplitude by the square root of this number gives completeness. -/
theorem completeness (x y : Input J d) :
    ∑ t : J → Fin d, (if total x = total y then conj (amplitude t x) * amplitude t y else 0) =
    if x = y then (Fintype.card (J → Fin d) : ℂ) else 0 := by
  by_cases h : total x = total y
  · have he : x.2 = y.2 ↔ x = y := by
      constructor
      · intro same
        unfold total at h
        rw [same] at h
        exact Prod.ext (Fin.val_injective (Nat.add_right_cancel h)) same
      · rintro rfl
        rfl
    simp only [if_pos h, full_sum, he]
  · have ne : x ≠ y := fun t => h (congrArg total t)
    simp [h,ne]

theorem normalized_completeness (x y : Input J d) :
    (∑ t : J → Fin d, (if total x = total y then conj (amplitude t x) * amplitude t y else 0)) /
        (Fintype.card (J → Fin d) : ℂ) =
    if x = y then (1 : ℂ) else 0 := by
  rw [completeness]
  have hi : Fintype.card (J → Fin d) ≠ 0 :=
    (Fintype.card_pos_iff.mpr ⟨x.2⟩).ne'
  by_cases he : x = y
  · rw [if_pos he, if_pos he, div_self (by exact_mod_cast hi)]
  · simp [he]

end Relay

namespace Tree
variable {V E : Type*} (T : Tree V E) [Fintype E]
variable {I : E → Type*} [∀ e, Fintype (I e)] (q : ∀ e, I e → ℤ)
variable (r : ∀ e, I e → I e → ℂ)

theorem net_diff (D n m : E → ℤ) (x : V) :
    T.total D n x - T.total D m x = T.net (n-m) x := by
  unfold total net
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hp : T.pos e = x <;> by_cases hn : T.neg e = x <;>
    simp [hp,hn]

def residual [Fintype V] (D n : E → ℤ) (u v : E → ℝ) : ℝ :=
  (∑ e, (n e • u e + (D e - n e) • v e)) -
    ∑ x, T.total D n x • T.liftPhase (u-v) x

/-- Relative canonical phase moment on compressed clocks. The ket and bra have
their own total occupations. u and v are the endpoint phases reported by a given
outcome of the local Fourier instruments. Scalar normalization is omitted here,
as it cancels when the output state is conditioned on that outcome. -/
def output [Fintype V] (D : E → ℤ) (u v : E → ℝ) (a b : V) (k : ℤ) : ℂ :=
  ∑ x : ∀ e, I e × I e,
    let n := fun e => q e (x e).1
    let m := fun e => q e (x e).2
    if ∀ z, T.total D n z - T.total D m z =
      (if a = z then k else 0) - (if b = z then k else 0)
    then Complex.exp (((T.residual D n u v - T.residual D m u v : ℝ) : ℂ) * Complex.I) *
      ∏ e, r e (x e).1 (x e).2
    else 0

/-- The same correction works on every pair, harmonic and outcome.
This algebraic statement does not yet use entrywise positivity. -/
theorem output_coefficient [Fintype V] (D : E → ℤ) (u v : E → ℝ) (a b : V) (k : ℤ) :
    T.output q r D u v a b k =
      T.coefficient (charge q) (fun e p => r e p.1 p.2) a b k := by
  unfold output coefficient
  apply Finset.sum_congr rfl
  intro x _
  simp only [residual, full_correction, sub_self, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, net_diff, flow_balance, charge]
  rfl

theorem output_sharp [Fintype V] (hq : ∀ e, Function.Injective (q e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (pos : ∀ e i j, r e i j = (‖r e i j‖ : ℂ))
    (D : E → ℤ) (u v : E → ℝ) (a b : V) (k : ℤ) :
    T.output q r D u v a b k =
      ((∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)),
        link (charge q) (mag r) e k : ℝ) : ℂ) := by
  rw [output_coefficient, ← T.matrix_path_product q r hq hn hr a b k]
  unfold coefficient
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : T.IsFlow a b k (fun e => charge q e (x e))
  · rw [if_pos h,if_pos h, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun e _ => pos e _ _
  · rw [if_neg h,if_neg h,Complex.ofReal_zero]

theorem output_trace [Fintype V] (hq : ∀ e, Function.Injective (q e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (pos : ∀ e i j, r e i j = (‖r e i j‖ : ℂ))
    (D : E → ℤ) (u v : E → ℝ) (a : V) :
    T.output q r D u v a a 0 = 1 := by
  rw [output_sharp T q r hq hn hr pos D u v a a 0]
  simp

end Tree

namespace Response
variable {Ω : Type*} [Fintype Ω]

/-- From positive two-by-two minors and normalized diagonal response probabilities
to the scalar norm contraction needed for the branch-averaged bound. -/
theorem contraction (D : Ω → ℂ) (p q : Ω → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (normp : ∑ s, p s = 1) (normq : ∑ s, q s = 1)
    (minor : ∀ s, ‖D s‖^2 ≤ p s * q s) :
    ∑ s, ‖D s‖ ≤ 1 := by
  have h : ∀ s, 2*‖D s‖ ≤ p s + q s := by
    intro s
    have hsq : (2*‖D s‖)^2 ≤ (p s + q s)^2 := by
      nlinarith [minor s, sq_nonneg (p s - q s)]
    -- Nonnegativity is required for the right side here.
    exact le_of_sq_le_sq hsq (add_nonneg (hp s) (hq s))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, normp, normq] at hh
  linarith

end Response

namespace Tree
variable {V E : Type*} (T : Tree V E) [Fintype E]
variable {I : E → Type*} [∀ e, Fintype (I e)] (q : ∀ e, I e → ℤ)
variable (r : ∀ e, I e → I e → ℂ)

def CovariantEntry (a b : V) (k : ℤ) (f : E → ℤ) (z : ℂ) : Prop :=
  ∀ (p : V → ℤ) (t : ℝ),
    Complex.exp (((t * ↑((∑ e, f e * T.grad p e) - k * (p a - p b)) : ℝ) : ℂ)
      * Complex.I) * z = z

theorem forbidden_zero (a b : V) (k : ℤ) (f : E → ℤ) (z : ℂ)
    (cov : T.CovariantEntry a b k f z)
    (bad : ¬ T.IsFlow a b k f) : z = 0 := by
  obtain ⟨p,hp⟩ := not_forall.mp bad
  let n : ℤ := (∑ e, f e * T.grad p e) - k * (p a - p b)
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hp : n ≠ 0)
  have H := cov p (Real.pi / (n:ℝ))
  change Complex.exp ((((Real.pi / (n:ℝ)) * (n:ℝ) : ℝ) : ℂ) * Complex.I) * z = z at H
  rw [div_mul_cancel₀ _ hn, Complex.exp_pi_mul_I] at H
  by_contra hz
  have hc := mul_right_cancel₀ hz (H.trans (one_mul z).symm)
  norm_num at hc

/-- Finite branch-averaged converse directly from scalar covariance, output
probabilities and their two-by-two response inequalities. P is indexed by the
input charge label vector and the outcome. No independence of outcomes is assumed. -/
theorem averaged_converse {Ω : Type*} [Fintype Ω]
    (hq : ∀ e, Function.Injective (q e)) (hn : ∀ e, ∑ j, ‖r e j j‖ = 1)
    (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (a b : V) (k : ℤ)
    (D : Ω → (∀ e, I e × I e) → ℂ) (P : (∀ e, I e) → Ω → ℝ)
    (nonneg : ∀ n s, 0 ≤ P n s) (norm : ∀ n, ∑ s, P n s = 1)
    (minor : ∀ s x, ‖D s x‖^2 ≤ P (fun e => (x e).1) s * P (fun e => (x e).2) s)
    (cov : ∀ s x, T.CovariantEntry a b k (fun e => charge q e (x e)) (D s x)) :
    (∑ s, ‖∑ x : ∀ e, I e × I e, D s x * ∏ e, r e (x e).1 (x e).2‖) ≤
      ∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)),
        link (charge q) (mag r) e k := by
  rw [← T.matrix_path_product q r hq hn hr a b k]
  refine le_trans (Finset.sum_le_sum fun s _ => norm_sum_le _ _) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : T.IsFlow a b k (fun e => charge q e (x e))
  · rw [if_pos h]
    simp only [norm_mul, norm_prod, ← Finset.sum_mul, mag]
    have H : ∑ s, ‖D s x‖ ≤ 1 :=
      Response.contraction (fun s => D s x) (P (fun e => (x e).1))
        (P (fun e => (x e).2)) (nonneg _) (nonneg _) (norm _) (norm _) (fun s => minor s x)
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) H
  · rw [if_neg h]
    have h0 : ∀ s, D s x = 0 := fun s =>
      T.forbidden_zero a b k (fun e => charge q e (x e)) (D s x) (cov s x) h
    simp [h0]

end Tree
end Relational

/-!
## Wiring the local relays

Use a common padded port dimension. At a vertex the reference input is the
zero level. Unused ports for nonincident edges are also fixed at zero. This
adds redundant outcomes but permits a uniform outcome space at every vertex.
-/
namespace Relational
open ComplexConjugate

def phasor (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)

theorem phasor_add (a b : ℝ) : phasor (a+b) = phasor a * phasor b := by
  simp [phasor,add_mul,Complex.exp_add]

theorem phasor_conj (a : ℝ) : conj (phasor a) = phasor (-a) := by
  simp [phasor,← Complex.exp_conj]

theorem phasor_sum {J : Type*} [Fintype J] (f : J → ℝ) :
    (∏ i, phasor (f i)) = phasor (∑ i, f i) := by
  simp only [phasor,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

namespace Relay
variable {J : Type*} [Fintype J] {d : ℕ}

theorem amplitude_phase (t : J → Fin d) (x : Input J d) :
    amplitude t x = phasor (∑ i, (↑(x.2 i).val : ℤ) • angle (t i)) := by
  rw [← phasor_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [phasor,root,← Complex.exp_nat_mul,zsmul_eq_mul,Int.cast_natCast,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
end Relay

namespace Tree
variable {V E : Type*} (T : Tree V E) [Fintype E]
variable {d : ℕ} [NeZero d] {I : E → Type*}
variable (l h : ∀ e, I e → Fin d) (D : E → ℤ)

def ports (i : ∀ e, I e) (z : V) : Relay.Input E d :=
  (0, fun e => if T.pos e = z then l e (i e) else if T.neg e = z then h e (i e) else 0)

def levels (i : ∀ e, I e) : E → ℤ := fun e => (l e (i e)).val

variable (fixed : ∀ e j, (↑(l e j).val : ℤ) + (h e j).val = D e)

omit [Fintype E] in
include fixed in
theorem port_value (i : ∀ e, I e) (z : V) (e : E) :
    (↑((T.ports l h i z).2 e).val : ℤ) =
      (if T.pos e = z then levels l i e else 0) +
      (if T.neg e = z then D e - levels l i e else 0) := by
  have ne : T.pos e ≠ T.neg e := (T.adj e).ne
  by_cases hp : T.pos e = z
  · subst z
    simp [ports,levels,Ne.symm ne]
  · by_cases hn : T.neg e = z
    · simp [ports,levels,hp,hn,← fixed e (i e)]
    · simp [ports,hp,hn]

include fixed in
theorem ports_total (i : ∀ e, I e) (z : V) :
    (Relay.total (T.ports l h i z) : ℤ) = T.total D (levels l i) z := by
  unfold Relay.total
  rw [show (T.ports l h i z).1.val = 0 from rfl, zero_add, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun e _ => T.port_value l h D fixed i z e)

variable [Fintype V]

def plusAngle (t : V → E → Fin d) (e : E) := Relay.angle (t (T.pos e) e)
def minusAngle (t : V → E → Fin d) (e : E) := Relay.angle (t (T.neg e) e)

include fixed in
theorem tensor_phase (t : V → E → Fin d) (i : ∀ e, I e) :
    (∏ z, Relay.amplitude (t z) (T.ports l h i z)) =
      phasor (∑ e, (levels l i e • T.plusAngle t e +
        (D e - levels l i e) • T.minusAngle t e)) := by
  simp_rw [Relay.amplitude_phase, phasor_sum, T.port_value l h D fixed]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp [add_smul,ite_smul,Finset.sum_add_distrib,plusAngle,minusAngle]

/-- Coefficient on the output tuple of summed local occupations. Each vertex
applies its local Fourier map, receives the correction and rotates its output.
The common scalar factor is accounted for in branchMoment below. -/
def corrected (t : V → E → Fin d) (i : ∀ e, I e) : ℂ :=
  let p := T.liftPhase (T.plusAngle t - T.minusAngle t)
  ∏ z, (Relay.amplitude (t z) (T.ports l h i z) *
    phasor (-((↑(Relay.total (T.ports l h i z)) : ℤ) • p z)))

include fixed in
theorem corrected_eq (t : V → E → Fin d) (i : ∀ e, I e) :
    T.corrected l h t i =
      phasor (T.residual D (levels l i) (T.plusAngle t) (T.minusAngle t)) := by
  unfold corrected
  simp only [Finset.prod_mul_distrib, T.tensor_phase l h D fixed,
    T.ports_total l h D fixed, phasor_sum, Finset.sum_neg_distrib, ← phasor_add,
    residual, sub_eq_add_neg]

variable [∀ e, Fintype (I e)] (r : ∀ e, I e → I e → ℂ)

/-- Contribution of one outcome to the unconditioned canonical moment. The
denominator counts all tuples of local outcomes. -/
def branchMoment (t : V → E → Fin d) (a b : V) (k : ℤ) : ℂ :=
  (∑ x : ∀ e, I e × I e,
    let i := fun e => (x e).1
    let j := fun e => (x e).2
    if ∀ z, (↑(Relay.total (T.ports l h i z)) : ℤ) - Relay.total (T.ports l h j z) =
      (if a = z then k else 0) - (if b = z then k else 0)
    then (T.corrected l h t i * conj (T.corrected l h t j)) * ∏ e, r e (x e).1 (x e).2
    else 0) / (Fintype.card (V → E → Fin d) : ℂ)

def labels (e : E) (i : I e) : ℤ := (l e i).val

include fixed in
theorem branch_eq (t : V → E → Fin d) (a b : V) (k : ℤ) :
    T.branchMoment l h r t a b k =
    T.output (labels l) r D (T.plusAngle t) (T.minusAngle t) a b k /
       (Fintype.card (V → E → Fin d) : ℂ) := by
  unfold branchMoment output
  simp only [T.ports_total l h D fixed, T.corrected_eq l h D fixed, phasor_conj,
    ← phasor_add, ← sub_eq_add_neg]
  rfl

include fixed in
theorem tree_synchronization
    (hq : ∀ e, Function.Injective (labels l e))
    (hn : ∀ e, ∑ j, ‖r e j j‖ = 1) (hr : ∀ e i j, ‖r e i j‖ = ‖r e j i‖)
    (pos : ∀ e i j, r e i j = (‖r e i j‖ : ℂ)) (a b : V) (k : ℤ) :
    ∑ t : V → E → Fin d, T.branchMoment l h r t a b k =
      ((∏ e ∈ Finset.univ.filter (fun e => ¬(T.side e a ↔ T.side e b)),
        link (charge (labels l)) (mag r) e k : ℝ) : ℂ) := by
  simp_rw [T.branch_eq l h D fixed r, T.output_sharp (labels l) r hq hn hr pos]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (V → E → Fin d) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩).ne'
  exact mul_div_cancel₀ _ hc

end Tree
end Relational
