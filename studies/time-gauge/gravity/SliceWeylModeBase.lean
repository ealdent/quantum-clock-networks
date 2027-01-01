import LatticeTTBase

/-! # The four-dimensional curvature convention and its flat linearization

An event is represented by the metric and its first and second coordinate
derivatives. Indices of differentiation come first. The index `none` is
conformal time, and `some i` is a spatial coordinate. All four curvature
indices are lowered. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

abbrev Axis := Option I
abbrev One := Axis → ℝ
abbrev Two := Axis → One
abbrev Three := Axis → Two
abbrev Four := Axis → Three

def Symmetric (g : Two) : Prop := ∀ i j, g i j = g j i

def sign : One
  | none => -1
  | some _ => 1

def flat : Two := fun i j => if i = j then sign i else 0

structure Dual (g b : Two) : Prop where
  sym : Symmetric g
  inv : Symmetric b
  cancel : ∀ i j, ∑ k, b i k * g k j = if i = j then 1 else 0

theorem flat_sym : Symmetric flat := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · simp [flat,h,Ne.symm h]

theorem flat_dual : Dual flat flat := by
  refine ⟨flat_sym,flat_sym,?_⟩
  intro i j
  simp only [flat,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : i = j
  · subst j; cases i <;> simp [sign]
  · simp [h]

def trace (b g : Two) : ℝ := ∑ i, ∑ j, b i j * g i j

def dot4 (b : Two) (u v : One) : ℝ := trace b (fun i j => u i * v j)

/-- First-kind Christoffel symbol with the lowered output index last. -/
def connection (d : Three) (i j : Axis) : One :=
  fun l => (d i l j + d j l i - d l i j) / 2

/-- The part of the all-lowered Riemann tensor linear in the second jet. -/
def curvature (D : Four) : Four := fun i j k l =>
  (D j k i l + D i l j k - D i k j l - D j l i k) / 2

/-- Coordinate Riemann tensor using the first-kind connection. -/
def riemann (b : Two) (d : Three) (D : Four) : Four := fun i j k l =>
  curvature D i j k l + dot4 b (connection d i l) (connection d j k)
    - dot4 b (connection d i k) (connection d j l)

def ricci (b : Two) (R : Four) : Two := fun j l =>
  trace b (fun i k => R i j k l)

def kul (g S : Two) : Four := fun i j k l =>
  g i k * S j l - g i l * S j k - g j k * S i l + g j l * S i k

/-- Weyl projection in spacetime dimension four. -/
def weyl (g b : Two) (R : Four) : Four := fun i j k l =>
  R i j k l - kul g (ricci b R) i j k l / 2 +
    trace b (ricci b R) * kul g g i j k l / 12

def field (g b : Two) (d : Three) (D : Four) : Four :=
  weyl g b (riemann b d D)

/-- Flat linearized Weyl tensor. -/
def linear (D : Four) := weyl flat flat (curvature D)

def electric (W : Four) : Tensor ℝ := fun i j => W none (some i) none (some j)

/-- Magnetic convention Bᵢⱼ = εᵢᵏˡ Cₖₗⱼ₀ / 2 in the positive orientation
of the three marked spatial coordinates. -/
def magnetic (W : Four) : Tensor ℝ := fun i j =>
  ![(W (some 1) (some 2) (some j) none - W (some 2) (some 1) (some j) none)/2,
    (W (some 2) (some 0) (some j) none - W (some 0) (some 2) (some j) none)/2,
    (W (some 0) (some 1) (some j) none - W (some 1) (some 0) (some j) none)/2] i

theorem flat_trace (g : Two) :
    trace flat g = -g none none + ∑ i, g (some i) (some i) := by
  simp [trace,flat,ite_mul,sign,Fintype.sum_option]

theorem trace_add (b g h : Two) : trace b (g+h) = trace b g + trace b h := by
  simp only [trace,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem trace_sub (b g h : Two) : trace b (g-h) = trace b g - trace b h := by
  simp only [trace,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem trace_scale (b g : Two) (s : ℝ) : trace b (s • g) = s * trace b g := by
  simp only [trace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm s]

theorem trace_scale_left (b g : Two) (s : ℝ) : trace (s • b) g = s * trace b g := by
  simp only [trace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem ricci_add (b : Two) (R S : Four) :
    ricci b (R+S) = ricci b R + ricci b S := by
  funext i j
  exact trace_add b (fun k l => R k i l j) (fun k l => S k i l j)

theorem ricci_scale (b : Two) (R : Four) (s : ℝ) :
    ricci b (s • R) = s • ricci b R := by
  funext i j
  exact trace_scale b (fun k l => R k i l j) s

theorem weyl_add (g b : Two) (R S : Four) :
    weyl g b (R+S) = weyl g b R + weyl g b S := by
  funext i j k l
  simp only [weyl,ricci_add,trace_add,kul,Pi.add_apply]
  ring

theorem curvature_add (D F : Four) : curvature (D+F) = curvature D + curvature F := by
  funext i j k l
  simp only [curvature,Pi.add_apply]
  ring

theorem linear_add (D F : Four) : linear (D+F) = linear D + linear F := by
  rw [linear,curvature_add,weyl_add]; rfl

#print axioms flat_dual
#print axioms flat_trace
#print axioms linear_add
end ADM.Slice.Tidal.Mode
