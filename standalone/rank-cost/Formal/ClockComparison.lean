import Formal.ClockPositive

/-!
Rayleigh tests on subgraphs, including the two copies used to turn on
one more coherent clock. All vectors are extended by zero outside a
trial subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type}

variable {Y : Type}

def pad (e : X ↪ Y) (u : X → ℝ) : Y → ℝ := Function.extend e u (fun _ => 0)

theorem pad_at (e : X ↪ Y) (u : X → ℝ) (i : X) : pad e u (e i) = u i :=
  e.injective.extend_apply _ _ _

theorem pad_out (e : X ↪ Y) (u : X → ℝ) {j : Y} (n : j ∉ Set.range e) : pad e u j = 0 :=
  Function.extend_apply' _ _ _ n

variable [Fintype X] [Fintype Y]

theorem mass_pad (e : X ↪ Y) (u : X → ℝ) : mass (pad e u) = mass u := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _ (fun _ n => by simp [pad_out e u n])
    (fun _ => by rw [pad_at])

namespace Kernel
variable (A : Kernel X) (K : Kernel Y)

theorem pair_pad (e d : X ↪ Y) (u v : X → ℝ) :
    K.pair (pad e u) (pad d v) = ∑ i, ∑ j, K.val (e i) (d j) * u i * v j := by
  symm
  apply Fintype.sum_of_injective e e.injective _ _ (fun _ n => by simp [pad_out e u n])
  intro i
  rw [pad_at]
  exact Fintype.sum_of_injective d d.injective _ _ (fun _ n => by simp [pad_out d v n])
    (fun _ => by rw [pad_at])

theorem form_pad (e : X ↪ Y) (h : ∀ i j, A.val i j = K.val (e i) (e j)) (u : X → ℝ) :
    K.form (pad e u) = A.form u := by
  rw [form,K.pair_pad]; simp only [form,pair,h]

theorem form_sub (e : X ↪ Y) (h : ∀ i j, A.val i j ≤ K.val (e i) (e j)) (u : X → ℝ)
    (nu : ∀ i, 0 ≤ u i) : A.form u ≤ K.form (pad e u) := by
  unfold form
  rw [K.pair_pad]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j) (nu i)) (nu j)

theorem dominated (e : X ↪ Y) (h : ∀ i j, A.val i j ≤ K.val (e i) (e j))
    {r : ℝ} (k : K.Bound r) : A.Bound r := by
  intro u
  refine (A.form_abs u).trans ((A.form_sub K e h _ (fun i => abs_nonneg (u i))).trans ?_)
  simpa only [mass_pad,mass_abs] using k (pad e (fun i => |u i|))

theorem vertical (e d : X ↪ Y) (h : ∀ i, 1 ≤ K.val (e i) (d i)) (u : X → ℝ)
    (nu : ∀ i, 0 ≤ u i) : mass u ≤ K.pair (pad e u) (pad d u) := by
  rw [K.pair_pad]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun j => K.val (e i) (d j) * u i * u j)
    (fun j _ => mul_nonneg (mul_nonneg (K.nn _ _) (nu i)) (nu j)) (mem_univ i))
  dsimp only
  rw [mul_assoc,← sq]
  exact le_mul_of_one_le_left (sq_nonneg _) (h i)

theorem mass_two (e d : X ↪ Y) (apart : ∀ i j, e i ≠ d j) (u : X → ℝ) (a : ℝ) :
    mass (fun j => pad e u j + a * pad d u j) = (1+a^2) * mass u := by
  have cross : ∀ j, pad d u j * pad e u j = 0 := by
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      have n : e i ∉ Set.range d := by rintro ⟨j,hj⟩; exact apart _ _ hj.symm
      rw [pad_out d u n,zero_mul]
    rw [pad_out e u h,mul_zero]
  rw [vary_mass,mass_pad,mass_pad]; simp [cross,add_mul]

variable [Nonempty X] [Nonempty Y]

theorem radius_mono (e : X ↪ Y) (h : ∀ i j, A.val i j ≤ K.val (e i) (e j)) :
    A.radius ≤ K.radius := A.least (A.dominated K e h K.bound)

theorem radius_equiv (e : X ≃ Y) (h : ∀ i j, A.val i j = K.val (e i) (e j)) :
    A.radius = K.radius := by
  apply le_antisymm (A.radius_mono K e.toEmbedding (fun i j => (h i j).le))
  apply K.radius_mono A e.symm.toEmbedding
  intro i j
  simpa using (h (e.symm i) (e.symm j)).ge

/-- A full copy, a second copy with lost adjacency at most d in
quadratic form, and a matching between them. -/
theorem two_copies (e d : X ↪ Y) (apart : ∀ i j, e i ≠ d j)
    (first : ∀ i j, A.val i j ≤ K.val (e i) (e j))
    (cross : ∀ i, 1 ≤ K.val (e i) (d i))
    (loss : ℝ) (second : ∀ u, (∀ i, 0 ≤ u i) →
      A.form u - loss * mass u ≤ K.form (pad d u))
    {a : ℝ} (na : 0 ≤ a) :
    (1+a^2) * A.radius + 2*a - loss*a^2 ≤ (1+a^2) * K.radius := by
  have ht := K.bound (fun j => pad e A.vector j + a * pad d A.vector j)
  rw [mass_two e d apart,A.unit,mul_one,K.vary] at ht
  have h0 := A.form_sub K e first A.vector A.nonneg
  have h1 := K.vertical d e (fun i => by rw [K.symm]; exact cross i) A.vector A.nonneg
  have h2 := second A.vector A.nonneg
  rw [A.unit] at h1 h2
  unfold radius at ht ⊢
  linarith [mul_le_mul_of_nonneg_left h1 na, mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]

end Kernel

end ClockNetwork
