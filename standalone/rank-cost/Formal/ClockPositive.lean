import Formal.ClockRayleigh

/-!
The maximizing vector is an eigenvector. On a connected block it is
strictly positive and the maximizing space is a single real line.
Propagation of zeros gives both statements without an eigensolver.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

namespace Kernel
variable (A : Kernel X)

theorem vary (u v : X → ℝ) (t : ℝ) : A.form (fun i => u i + t * v i) =
    A.form u + 2 * t * A.pair v u + t^2 * A.form v := by
  have e : A.form (fun i => u i + t * v i) =
      A.form u + t * A.pair v u + t * A.pair u v + t^2 * A.form v := by
    simp only [form,pair,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,A.pair_comm u v]; ring

theorem vary_mass (u v : X → ℝ) (t : ℝ) : mass (fun i => u i + t * v i) =
    mass u + 2 * t * (∑ i, v i * u i) + t^2 * mass v := by
  simp only [mass,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem no_linear_term {a b : ℝ} (h : ∀ t : ℝ, 2 * t * a ≤ t^2 * b) : a = 0 := by
  have pos : 0 < |b| + 1 := by positivity
  have test := h (a / (|b| + 1))
  field_simp at test
  by_contra n
  have h' : 0 < a^2 * (2 * (|b| + 1) - b) := by
    have ha := sq_pos_of_ne_zero n
    have hb : 0 < 2 * (|b| + 1) - b := by linarith [le_abs_self b,abs_nonneg b]
    positivity
  linarith

theorem achieves_eigen {r : ℝ} {u : X → ℝ} (h : A.Bound r)
    (e : A.form u = r * mass u) : A.Eigen r u := by
  intro i
  let v : X → ℝ := fun j => if j = i then 1 else 0
  have huv : A.pair v u = A.apply u i := by simp [A.pair_apply,v]
  have hv : (∑ j, v j * u j) = u i := by simp [v]
  apply sub_eq_zero.mp
  apply no_linear_term (b := r * mass v - A.form v)
  intro t
  have hh := h (fun j => u j + t * v j)
  rw [A.vary,vary_mass,e,huv,hv] at hh
  linarith

theorem eigen_achieves {r : ℝ} {u : X → ℝ} (h : A.Eigen r u) :
    A.form u = r * mass u := by
  simp only [form,A.pair_apply,h _,mass,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sub_eigen {r : ℝ} {u v : X → ℝ} (a : A.Eigen r u) (b : A.Eigen r v) (t : ℝ) :
    A.Eigen r (fun i => u i - t * v i) := by
  intro i
  have e : A.apply (fun j => u j - t * v j) i = A.apply u i - t * A.apply v i := by
    simp only [apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,a i,b i]; ring

/-- Propagation along positive matrix entries. -/
def Connected : Prop := ∀ P : X → Prop, (∃ i, P i) →
  (∀ i j, P i → 0 < A.val i j → P j) → ∀ j, P j

theorem zero_propagates {r : ℝ} {u : X → ℝ} (h : A.Eigen r u) (nn : ∀ i, 0 ≤ u i)
    {i j : X} (z : u i = 0) (e : 0 < A.val i j) : u j = 0 := by
  have s := h i
  rw [z,mul_zero] at s
  have m := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun k => A.val i k * u k) (fun k _ => mul_nonneg (A.nn i k) (nn k))).mp s j (mem_univ _)
  exact (mul_eq_zero.mp m).resolve_left e.ne'

theorem one_zero (c : A.Connected) {r : ℝ} {u : X → ℝ}
    (h : A.Bound r) (e : A.form u = r * mass u) {i : X} (z : u i = 0) : ∀ j, u j = 0 := by
  have m := A.achieves_eigen h (A.abs_achieves h e)
  refine c (fun j => u j = 0) ⟨i,z⟩ ?_
  intro k l hk t
  exact abs_eq_zero.mp (A.zero_propagates m (fun _ => abs_nonneg _) (abs_eq_zero.mpr hk) t)

variable [Nonempty X]

theorem eigen : A.Eigen A.radius A.vector := A.achieves_eigen A.bound A.optimum

theorem positive (c : A.Connected) (i : X) : 0 < A.vector i := by
  refine lt_of_le_of_ne (A.nonneg i) (fun e => ?_)
  have z := A.one_zero c A.bound A.optimum e.symm
  have s := A.unit
  simp [mass,z] at s

theorem rigid (c : A.Connected) {u : X → ℝ} (e : A.form u = A.radius * mass u) :
    ∃ t : ℝ, ∀ i, u i = t * A.vector i := by
  obtain ⟨i⟩ := ‹Nonempty X›
  let t := u i / A.vector i
  have a := A.sub_eigen (A.achieves_eigen A.bound e) A.eigen t
  have z : u i - t * A.vector i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (A.positive c i).ne').symm
  exact ⟨t,fun j => sub_eq_zero.mp (A.one_zero c A.bound (A.eigen_achieves a) z j)⟩

end Kernel

end ClockNetwork
