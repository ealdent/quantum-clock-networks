import Formal.ClockSelection
import Mathlib.Analysis.Complex.Basic

/-!
Complex amplitudes and the physical sign. The linear map used here
has entry -1 for allowed clock changes and 0 otherwise. We control
the actual expectation Re ⟨ψ,Hψ⟩ over all product words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

def weight (ψ : X → ℂ) := ∑ x, Complex.normSq (ψ x)

def Kernel.H (A : Kernel X) (ψ : X → ℂ) (x : X) : ℂ := -∑ y, (A.val x y : ℂ) * ψ y

def Kernel.energy (A : Kernel X) (ψ : X → ℂ) : ℝ :=
  (∑ x, conj (ψ x) * A.H ψ x).re

theorem weight_split (ψ : X → ℂ) :
    weight ψ = mass (fun x => (ψ x).re) + mass (fun x => (ψ x).im) := by
  simp only [weight,Complex.normSq_apply,mass,← sum_add_distrib,sq]

theorem weight_scale (ψ : X → ℂ) (a : ℂ) :
    weight (fun x => a * ψ x) = Complex.normSq a * weight ψ := by
  simp [weight,Complex.normSq_mul,mul_sum]

theorem Kernel.hermitian (A : Kernel X) (u v : X → ℂ) :
    ∑ x, conj (u x) * A.H v x = ∑ x, conj (A.H u x) * v x := by
  simp only [H,map_neg,map_sum,map_mul,Complex.conj_ofReal,mul_neg,neg_mul,
    mul_sum,sum_mul,← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [A.symm]; ring

theorem Kernel.expand (A : Kernel X) (ψ : X → ℂ) :
    A.energy ψ = -∑ x, ∑ y, A.val x y * (conj (ψ x) * ψ y).re := by
  simp only [energy,H,mul_neg,mul_sum,sum_neg_distrib,Complex.neg_re,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [Complex.mul_re,Complex.mul_im]; ring

theorem Kernel.energy_split (A : Kernel X) (ψ : X → ℂ) :
    A.energy ψ = -(A.form (fun x => (ψ x).re) + A.form (fun x => (ψ x).im)) := by
  rw [A.expand]; congr 1
  simp only [form,pair,← sum_add_distrib,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Kernel.energy_ge_of_bound {A : Kernel X} {r : ℝ} (h : A.Bound r) (ψ : X → ℂ) :
    -r * weight ψ ≤ A.energy ψ := by
  rw [weight_split,A.energy_split]
  linarith [h (fun x => (ψ x).re),h (fun x => (ψ x).im)]

theorem Kernel.complex_eigen {A : Kernel X} {r : ℝ} {v : X → ℝ} (h : A.Eigen r v)
    (a : ℂ) (x : X) :
    A.H (fun y => a * (v y : ℂ)) x = -(r : ℂ) * (a * v x) := by
  have hc : (∑ y, (A.val x y : ℂ) * (v y : ℂ)) = r * (v x : ℂ) := by
    exact_mod_cast h x
  rw [neg_mul,mul_left_comm,← hc,mul_sum,H]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

section Network
variable {V B : Type} {G : SimpleGraph V} [DecidableEq V] [Fintype V] [Fintype B]

def ground (f : Policy G B) (x : Word G B) : ℂ := wave f univ x

theorem ground_unit (f : Policy G B) : weight (ground f) = 1 := by
  simp only [weight,ground,Complex.normSq_ofReal,← sq]
  exact wave_unit f _

theorem ground_eigen (f : Policy G B) (x : Word G B) :
    (full f univ).H (ground f) x = -(score G univ : ℂ) * ground f x := by
  simpa only [one_mul,ground] using Kernel.complex_eigen (wave_eigen f univ) 1 x

theorem ground_energy (f : Policy G B) : (full f univ).energy (ground f) = -score G univ := by
  rw [Kernel.energy_split]
  simp only [ground,Complex.ofReal_re,Complex.ofReal_im,wave_optimum]
  simp [Kernel.form,Kernel.pair]

theorem energy_bound (f : Policy G B) (ψ : Word G B → ℂ) :
    -score G univ * weight ψ ≤ (full f univ).energy ψ :=
  Kernel.energy_ge_of_bound (full_bound f univ) ψ

theorem priced_energy (f : Policy G B) (D : Finset V) (ψ : Word G B → ℂ) :
    ∑ x, bill f D x * Complex.normSq (ψ x) ≤
      (full f D).energy ψ + score G D * weight ψ := by
  rw [Kernel.energy_split,weight_split]
  simp only [Complex.normSq_apply,← sq,mul_add,sum_add_distrib]
  linarith [selection f D (fun x => (ψ x).re),selection f D (fun x => (ψ x).im)]

theorem unique_ground {f : Policy G B} {ψ : Word G B → ℂ} (n : weight ψ = 1) :
    (full f univ).energy ψ = -score G univ ↔
    ∃ a : ℂ, Complex.normSq a = 1 ∧ ∀ x, ψ x = a * ground f x := by
  constructor
  · intro e
    rw [Kernel.energy_split] at e
    have q := n
    rw [weight_split] at q
    have hi := full_bound f univ (fun x => (ψ x).im)
    have hr := full_bound f univ (fun x => (ψ x).re)
    have m := congrArg (fun t => score G univ * t) q
    obtain ⟨b,ub⟩ := unique_real (f := f) (u := fun x => (ψ x).re) (by linarith)
    obtain ⟨c,uc⟩ := unique_real (f := f) (u := fun x => (ψ x).im) (by linarith)
    let a : ℂ := ⟨b,c⟩
    have e' : ψ = fun x => a * ground f x := by
      funext x
      apply Complex.ext <;> simp [a,ground,Complex.mul_re,Complex.mul_im,ub,uc]
    rw [e',weight_scale,ground_unit,mul_one] at n
    exact ⟨a,n,congrFun e'⟩
  · rintro ⟨a,_,p⟩
    have h : ∀ x, (full f univ).H ψ x = -(score G univ : ℂ) * ψ x := by
      rw [show ψ = _ from funext p]
      exact Kernel.complex_eigen (wave_eigen f univ) a
    simp only [Kernel.energy,h,Complex.re_sum]
    calc
      _ = ∑ x, -score G univ * Complex.normSq (ψ x) := by
        apply sum_congr rfl
        intro x _
        simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
      _ = _ := by rw [← mul_sum,← weight,n,mul_one]

theorem populated {f : Policy G B} {x : Word G B} :
    ground f x ≠ 0 ↔ Grow f univ (blank G B) x := by
  constructor
  · intro n
    by_contra a
    exact n (by simp [ground,wave_off a])
  · intro p
    exact Complex.ofReal_ne_zero.mpr (wave_on p).ne'

end Network

end ClockNetwork
