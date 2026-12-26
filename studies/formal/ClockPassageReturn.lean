import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The return experiment tests the entire input ray after undoing a preparation.
At the midpoint only the clock label and memory are accessible. The other
register can include the probes, their references and any untouched ancillas.
The invariant holds term by term, even for a selection of Kraus indices. A
physical probability requires normalized input and a valid operation.
-/
noncomputable section
namespace ClockNetwork.PassageReturn
open Finset
open scoped ComplexConjugate

variable {I J M S L : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype S] [Fintype L]

def overlap (x y : I → ℂ) : ℂ := ∑ i, conj (x i) * y i

def applyMatrix (U : I → I → ℂ) (x : I → ℂ) (i : I) : ℂ := ∑ j, U i j * x j

def adjoint (U : I → I → ℂ) (i j : I) : ℂ := conj (U j i)

theorem undo {U : I → I → ℂ} [DecidableEq I]
    (h : ∀ i j, ∑ k, conj (U k i) * U k j = if i = j then 1 else 0) (x : I → ℂ) :
    applyMatrix (adjoint U) (applyMatrix U x) = x := by
  funext i
  simp only [applyMatrix, adjoint, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, h, ite_mul]

theorem adjoint_rule (U : I → I → ℂ) (x y : I → ℂ) :
    overlap x (applyMatrix (adjoint U) y) = overlap (applyMatrix U x) y := by
  simp only [overlap, applyMatrix, adjoint, mul_sum, map_sum, sum_mul, map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Flattening only changes index notation. -/
def ket (ψ : J → M → S → ℂ) (i : (J × M) × S) := ψ i.1.1 i.1.2 i.2

/-- Reduced density matrix on the accessible pair. -/
def reduced (ψ : J → M → S → ℂ) (u v : J × M) : ℂ :=
  ∑ s, ψ u.1 u.2 s * conj (ψ v.1 v.2 s)

/-- One branch of the local operation, tensored with identity on S. -/
def act (K : J × M → J × M → ℂ) (x : (J × M) × S → ℂ) (i : (J × M) × S) : ℂ :=
  ∑ v, K i.1 v * x (v, i.2)

def amplitude (K : J × M → J × M → ℂ) (ψ : J → M → S → ℂ) : ℂ :=
  overlap (ket ψ) (act K (ket ψ))

theorem contraction (K : J × M → J × M → ℂ) (ψ : J → M → S → ℂ) :
    amplitude K ψ = ∑ u, ∑ v, K u v * reduced ψ v u := by
  unfold amplitude overlap
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  simp only [act, ket, reduced, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun s _ => by ring

/-- Sum the probabilities for returning to the input ray over all branches. -/
def echo (K : L → J × M → J × M → ℂ) (ψ : J → M → S → ℂ) : ℝ :=
  ∑ l, Complex.normSq (amplitude (K l) ψ)

/-- Prepare by U, apply the local instrument, apply U†, then project onto x.
For unitary U, the column identity in `undo` makes U† its inverse. -/
theorem protocol (U : (J × M) × S → (J × M) × S → ℂ) (x : (J × M) × S → ℂ)
    (K : L → J × M → J × M → ℂ) (ψ : J → M → S → ℂ) (h : applyMatrix U x = ket ψ) :
    (∑ l, Complex.normSq (overlap x (applyMatrix (adjoint U)
      (act (K l) (applyMatrix U x))))) = echo K ψ := by
  simp only [adjoint_rule, h, echo, amplitude]

theorem invariant (K : L → J × M → J × M → ℂ) (ψ φ : J → M → S → ℂ)
    (h : reduced ψ = reduced φ) : echo K ψ = echo K φ := by
  simp only [echo, contraction, h]

/-- Four-label experiment. a j is the entire memory state associated with
label j. It may consist of multiple identical records in the standard basis. -/
def mid (R : J → S → ℂ) (a : J → M → ℂ) (j : J) (m : M) (s : S) : ℂ :=
  R j s * a j m / 2

variable [DecidableEq J]

omit [Fintype J] [Fintype M] in
theorem shared (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0) :
    reduced (mid R a) = fun u v =>
      if u.1 = v.1 then a u.1 u.2 * conj (a v.1 v.2) / 4 else 0 := by
  funext u v
  calc
    _ = (∑ s, R u.1 s * conj (R v.1 s)) * (a u.1 u.2 * conj (a v.1 v.2) / 4) := by
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      simp only [mid, map_div₀, map_mul, map_ofNat]
      ring
    _ = _ := by rw [hR]; split <;> simp

theorem readers (K : L → J × M → J × M → ℂ) (a : J → M → ℂ) (R T : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (hT : ∀ j k, ∑ s, T j s * conj (T k s) = if j = k then 1 else 0) :
    echo K (mid R a) = echo K (mid T a) := by
  apply invariant
  rw [shared a R hR, shared a T hT]

variable [DecidableEq M]

/-- Attach a label-dependent hidden pure state with amplitudes b j l.
When l is ignored these are Kraus matrices for the induced operation. -/
def tag (b : J → L → ℂ) (l : L) (u v : J × M) : ℂ :=
  if u = v then b u.1 l else 0

theorem complete (b : J → L → ℂ) (hb : ∀ j, ∑ l, Complex.normSq (b j l) = 1)
    (u v : J × M) :
    (∑ l, ∑ w, conj (tag b l w u) * tag b l w v) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst v
    simp [tag, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, hb]
  · simp [tag, h, Ne.symm h]

omit [Fintype L] in
theorem tag_amplitude (b : J → L → ℂ) (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (l : L) :
    amplitude (tag b l) (mid R a) = (∑ j, b j l) / 4 := by
  rw [contraction, shared a R hR]
  simp only [tag, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_conj, div_eq_mul_inv, ← mul_sum, ← sum_mul, ← Complex.ofReal_sum, ha,
    Complex.ofReal_one, one_mul]

theorem tag_return (b : J → L → ℂ) (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) :
    echo (tag b) (mid R a) = ∑ l, Complex.normSq ((∑ j, b j l) / 4) := by
  simp only [echo, tag_amplitude b a R hR ha]

theorem clean (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (d : Fintype.card J = 4) :
    echo (tag (fun (_ : J) (_ : Unit) => 1)) (mid R a) = 1 := by
  rw [tag_return _ a R hR ha]
  simp [d]

theorem copied (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (d : Fintype.card J = 4) :
    echo (tag (fun j l => if j = l then 1 else 0)) (mid R a) = 1/4 := by
  rw [tag_return _ a R hR ha]
  simp [d, Complex.normSq_ofNat]

omit [DecidableEq M] in
/-- The orthonormal rows and normalized pointer amplitudes produce an
input of unit norm exactly when the label count matches the denominator. -/
theorem normalized (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (d : Fintype.card J = 4) :
    overlap (ket (mid R a)) (ket (mid R a)) = 1 := by
  classical
  have h := tag_amplitude (fun (_ : J) (_ : Unit) => 1) a R hR ha ()
  have hid : act (tag (fun (_ : J) (_ : Unit) => 1) ()) (ket (mid R a)) = ket (mid R a) := by
    funext i
    simp [act, tag, ite_mul]
  simpa [amplitude, hid, d] using h

omit [DecidableEq J] in
theorem spread (x : J → ℂ) (d : Fintype.card J = 4) :
    (∑ j, ∑ k, Complex.normSq (x j - x k)) =
      8 * (∑ j, Complex.normSq (x j)) - 2 * Complex.normSq (∑ j, x j) := by
  have h : (∑ j, ∑ k, (x j * conj (x k)).re) = Complex.normSq (∑ j, x j) := by
    simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul, Complex.mul_conj,
      Complex.ofReal_re]
  simp only [Complex.normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, h,
    sum_const, card_univ, d, nsmul_eq_mul]
  ring

/-- Full loss of return is exactly the dispersion of the hidden states.
The sum uses ordered pairs and includes the diagonal zeros. -/
theorem loss (b : J → L → ℂ) (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (d : Fintype.card J = 4)
    (hb : ∀ j, ∑ l, Complex.normSq (b j l) = 1) :
    (∑ l, ∑ j, ∑ k, Complex.normSq (b j l - b k l)) =
      32 * (1 - echo (tag b) (mid R a)) := by
  have tot : (∑ l, ∑ j, Complex.normSq (b j l)) = 4 := by rw [sum_comm]; simp [hb,d]
  have each (l : L) := spread (fun j => b j l) d
  rw [tag_return _ a R hR ha]
  simp only [each, sum_sub_distrib, ← mul_sum, tot, Complex.normSq_div,
    Complex.normSq_ofNat]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

/-- A return of one needs the same *vectors* on every label. A difference of
phases can lower the return even when the environment cannot distinguish rays. -/
theorem perfect_iff (b : J → L → ℂ) (a : J → M → ℂ) (R : J → S → ℂ)
    (hR : ∀ j k, ∑ s, R j s * conj (R k s) = if j = k then 1 else 0)
    (ha : ∀ j, ∑ m, Complex.normSq (a j m) = 1) (d : Fintype.card J = 4)
    (hb : ∀ j, ∑ l, Complex.normSq (b j l) = 1) :
    echo (tag b) (mid R a) = 1 ↔ ∀ j k, b j = b k := by
  have h := loss b a R hR ha d hb
  constructor
  · intro he j k
    rw [he, sub_self, mul_zero] at h
    funext l
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    refine le_antisymm (le_trans ?_ h.le) (Complex.normSq_nonneg _)
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ l))
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _) (mem_univ j))
    exact single_le_sum (fun i _ => Complex.normSq_nonneg (b j l - b i l)) (mem_univ k)
  · intro he
    have hzero (l : L) (j k : J) : b j l - b k l = 0 := by rw [he j k, sub_self]
    simp only [hzero, Complex.normSq_zero, sum_const_zero] at h
    linarith

end ClockNetwork.PassageReturn
