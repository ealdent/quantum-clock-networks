import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite real symmetric matrices with nonnegative entries. We maximize
the adjacency form, so the physical energy is its negative. The proof
uses compactness, an absolute-value comparison and a coordinate variation.
No irreducibility or positivity of the eigenvector is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

structure Kernel (X : Type) where
  val : X → X → ℝ
  symm : ∀ i j, val i j = val j i
  nn : ∀ i j, 0 ≤ val i j

variable {X : Type} [Fintype X]

def mass (u : X → ℝ) : ℝ := ∑ i, (u i)^2

theorem mass_nn (u : X → ℝ) : 0 ≤ mass u := sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_mass (u : X → ℝ) (i : X) : (u i)^2 ≤ mass u :=
  single_le_sum (f := fun j => (u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem mass_zero {u : X → ℝ} (h : mass u = 0) : ∀ i, u i = 0 := by
  intro i; nlinarith [sq_le_mass u i]

theorem mass_scale (u : X → ℝ) (a : ℝ) :
    mass (fun i => a * u i) = a^2 * mass u := by
  simp [mass,mul_pow,mul_sum]

theorem mass_abs (u : X → ℝ) : mass (fun i => |u i|) = mass u := by simp [mass]

namespace Kernel

variable (A : Kernel X)

def apply (u : X → ℝ) (i : X) : ℝ := ∑ j, A.val i j * u j

def pair (u v : X → ℝ) : ℝ := ∑ i, ∑ j, A.val i j * u i * v j

def form (u : X → ℝ) := A.pair u u

def Eigen (r : ℝ) (u : X → ℝ) : Prop := ∀ i, A.apply u i = r * u i

def Bound (r : ℝ) : Prop := ∀ u, A.form u ≤ r * mass u

theorem pair_comm (u v : X → ℝ) : A.pair u v = A.pair v u := by
  unfold pair
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [A.symm j i]; ring

theorem pair_apply (u v : X → ℝ) : A.pair u v = ∑ i, u i * A.apply v i := by
  simp only [pair,apply,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_abs (u : X → ℝ) : A.form u ≤ A.form (fun i => |u i|) := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc,← abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (A.nn i j)

theorem form_scale (u : X → ℝ) (a : ℝ) :
    A.form (fun i => a * u i) = a^2 * A.form u := by
  simp only [form,pair,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem abs_achieves {r : ℝ} (h : A.Bound r) {u : X → ℝ}
    (e : A.form u = r * mass u) : A.form (fun i => |u i|) = r * mass (fun i => |u i|) := by
  exact le_antisymm (h _) (by rw [mass_abs,← e]; exact A.form_abs u)

theorem unit_bound (r : ℝ) (h : ∀ u, mass u = 1 → A.form u ≤ r) : A.Bound r := by
  intro u
  rcases (mass_nn u).eq_or_lt with z | pos
  · simp [form,pair,mass_zero z.symm,z.symm]
  let a := (Real.sqrt (mass u))⁻¹
  have one : a^2 * mass u = 1 := by
    rw [show a = _ from rfl,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have aux := h (fun i => a * u i) (by rw [mass_scale,one])
  rw [A.form_scale] at aux
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by unfold a; positivity)
  rwa [mul_left_comm (a^2) r,one,mul_one]

private def sphere (X : Type) [Fintype X] := {u : X → ℝ | mass u = 1}

private theorem compact_sphere : IsCompact (sphere X) := by
  have h : Continuous (fun u : X → ℝ => mass u) := by unfold mass; fun_prop
  have sub : sphere X ⊆ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
    intro u hu
    have b (i : X) := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp
      ((sq_le_mass u i).trans_eq (show mass u = 1 from hu)))
    exact ⟨fun i => (b i).1,fun i => (b i).2⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_eq h continuous_const) sub

theorem top [Nonempty X] : ∃ v, mass v = 1 ∧ (∀ i, 0 ≤ v i) ∧ A.Bound (A.form v) := by
  obtain ⟨i⟩ := ‹Nonempty X›
  have ex : (sphere X).Nonempty := by
    refine ⟨fun j => if j = i then 1 else 0,?_⟩
    change mass _ = 1
    simp [mass,ite_pow]
  have cont : Continuous A.form := by unfold form pair; fun_prop
  obtain ⟨u,hu,h⟩ := compact_sphere.exists_isMaxOn ex cont.continuousOn
  refine ⟨fun i => |u i|,by rw [mass_abs]; exact hu,fun _ => abs_nonneg _,?_⟩
  exact A.unit_bound _ fun _ hw => (h hw).trans (A.form_abs u)

variable [Nonempty X]

def vector : X → ℝ := A.top.choose
def radius : ℝ := A.form A.vector

theorem unit : mass A.vector = 1 := A.top.choose_spec.1
theorem nonneg (i : X) : 0 ≤ A.vector i := A.top.choose_spec.2.1 _
theorem bound : A.Bound A.radius := A.top.choose_spec.2.2
theorem optimum : A.form A.vector = A.radius * mass A.vector := by
  rw [A.unit,mul_one]; rfl

theorem least {r : ℝ} (h : A.Bound r) : A.radius ≤ r := by
  simpa only [A.unit,mul_one] using h A.vector

end Kernel
end ClockNetwork
