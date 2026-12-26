import Formal.ClockTokenLaw

/-!
Each site has a quantum program register with an independent local
field. The field acts only while that site is dormant. Its zero-energy
condition is a cross product, so deterministic settings and complex
phases are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

abbrev Board (G : SimpleGraph V) (B : Type) := ∀ i : V, Bool → View G B i → B

def run (F : Board G B) (p : V → Bool) : Policy G B := fun i => F i (p i)

theorem dormant {F : Board G B} {p q : V → Bool} {t i : V} {x : Word G B}
    (d : x i = none) (same : ∀ j, j ≠ i → p j = q j) (v : Valid (run F p) t x) :
    Valid (run F q) t x := by
  refine ⟨⟨?_,v.honest.contents,v.honest.pair⟩,v.count⟩
  intro j m b hj
  have e : j ≠ i := by rintro rfl; simp [d] at hj
  rw [v.honest.output j _ _ hj,run,run,same _ e]

/-- One unit vector per site. -/
structure Field (V : Type) where
  amp : V → Bool → ℂ
  unit : ∀ i, ∑ b, Complex.normSq (amp i b) = 1

variable [Fintype V] (h : Field V)

def init (p : V → Bool) : ℂ := ∏ i, h.amp i (p i)

theorem init_unit : weight (init h) = 1 := by
  simp only [weight,init,map_prod]
  rw [← Fintype.prod_sum (fun i b => Complex.normSq (h.amp i b))]
  simp only [h.unit,prod_const_one]

def Compatible (u : (V → Bool) → ℂ) :=
  ∀ (p : V → Bool) (i : V) (b : Bool),
    h.amp i b * u p = h.amp i (p i) * u (Function.update p i b)

theorem init_compatible : Compatible h (init h) := by
  intro p i b
  let q := Function.update p i b
  have e : (∏ j ∈ univ.erase i, h.amp j (q j)) = ∏ j ∈ univ.erase i, h.amp j (p j) := by
    apply prod_congr rfl
    intro j hj; rw [show q j = p j from Function.update_of_ne (mem_erase.mp hj).1 ..]
  change _ * init h p = _ * init h q
  rw [init,init,← prod_erase_mul univ _ (mem_univ i),← prod_erase_mul univ
    (fun j => h.amp j (q j)) (mem_univ i),e,show q i = b from Function.update_self ..]
  ring

omit [Fintype V] in
theorem cross {u : (V → Bool) → ℂ} (hu : Compatible h u)
    (p q : V → Bool) (s : Finset V) (same : ∀ j, j ∉ s → p j = q j) :
    (∏ j ∈ s, h.amp j (q j)) * u p = (∏ j ∈ s, h.amp j (p j)) * u q := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [show p = q from funext fun j => same j (notMem_empty _)]
  | @insert i s n ih =>
    let r := Function.update p i (q i)
    have g : ∀ j, j ∉ s → r j = q j := by
      intro j hj
      by_cases e : j = i
      · subst j; exact Function.update_self ..
      rw [show r j = p j from Function.update_of_ne e ..]
      exact same j (by simp [hj,e])
    have e : (∏ j ∈ s, h.amp j (r j)) = ∏ j ∈ s, h.amp j (p j) := by
      apply prod_congr rfl
      intro j hj
      rw [show r j = p j from Function.update_of_ne (by rintro rfl; contradiction) ..]
    rw [prod_insert n,prod_insert n,mul_comm (h.amp i (q i)),mul_assoc,hu,
      mul_left_comm _ (h.amp i (p i)),mul_assoc (h.amp i (p i)) (∏ j ∈ s, h.amp j (p j)) (u q)]
    exact congrArg (h.amp i (p i) * ·) ((ih r g).trans (by rw [e]))

theorem product_only (u : (V → Bool) → ℂ) (hu : Compatible h u) :
    ∃ c : ℂ, ∀ p, u p = c * init h p := by
  obtain ⟨q,d⟩ : ∃ q, init h q ≠ 0 := by
    by_contra! n
    have e := init_unit h; simp [weight,n] at e
  refine ⟨u q / init h q,fun p => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff d,mul_comm,mul_comm (u q)]
  exact cross h hu p q univ (fun _ n => (n (mem_univ _)).elim)

theorem binary_prior (i : V) (b : Bool) :
    (∑ p : V → Bool, if p i = b then Complex.normSq (init h p) else 0) =
      Complex.normSq (h.amp i b) := by
  let w (j : V) (c : Bool) : ℝ := if j = i ∧ c ≠ b then 0 else Complex.normSq (h.amp j c)
  have one (j) (d : j ≠ i) : ∑ c, w j c = 1 := by simpa [w,d] using h.unit j
  have rows (p : V → Bool) :
      (if p i = b then Complex.normSq (init h p) else 0) = ∏ j, w j (p j) := by
    by_cases e : p i = b
    · rw [if_pos e,init,map_prod]
      refine prod_congr rfl fun j _ => ?_
      by_cases d : j = i
      · subst j; simp [w,e]
      simp [w,d]
    rw [if_neg e]
    exact (prod_eq_zero (mem_univ i) (by simp [w,e])).symm
  simp only [rows]
  rw [← Fintype.prod_sum w,Fintype.prod_eq_single i one,Fintype.sum_bool]
  cases b <;> simp [w]

end ClockNetwork.Program
