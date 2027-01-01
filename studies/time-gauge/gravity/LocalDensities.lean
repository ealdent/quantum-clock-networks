import Contact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import FluxPairing

/-! A language for local field densities. Coefficients are unrestricted
smooth periodic functions. The fields may be differentiated to any
finite order. Inverse square roots require positivity at each use.
We distinguish evaluations from their expressions. -/
noncomputable section
namespace Wheeler
open TorusSpace

abbrev Fields (J : Type) := J → R

inductive Density (J : Type)
  | coeff (c : R)
  | coord (j : J)
  | plus (f g : Density J)
  | times (f g : Density J)
  | spatial (i : Fin 3) (f : Density J)
  | invSqrt (f : Density J)

namespace Density
variable {J : Type}

def rootInv (f : R) : R := by
  classical
  exact if h : ∀ x, 0 < eval x f then
    ⟨fun x => (Real.sqrt (eval x f))⁻¹,
      ((smooth f).sqrt (fun x => (h x).ne')).inv (fun x => (Real.sqrt_pos.mpr (h x)).ne'),
      fun i x => congrArg (fun z => (Real.sqrt z)⁻¹) (periodic f i x)⟩ else 0

theorem root_eval {f : R} (h : ∀ x, 0 < eval x f) (x : Point) :
    eval x (rootInv f) = (Real.sqrt (eval x f))⁻¹ := by
  rw [rootInv, dif_pos h]
  rfl

def atField (z : Fields J) : Density J → R
  | coeff c => c
  | coord j => z j
  | plus f g => atField z f + atField z g
  | times f g => atField z f * atField z g
  | spatial i f => chart.d i (atField z f)
  | invSqrt f => rootInv (atField z f)

def Valid (z : Fields J) : Density J → Prop
  | coeff _ | coord _ => True
  | plus f g | times f g => Valid z f ∧ Valid z g
  | spatial _ f => Valid z f
  | invSqrt f => Valid z f ∧ ∀ x, 0 < eval x (atField z f)

def slope (w : Density J) :=
  times (coeff ((-1/2:ℝ) • (1:R))) (times (times w w) w)

theorem slope_at (z : Fields J) (w : Density J) :
    atField z (slope w) = (-1/2:ℝ) • ((atField z w)^3) := by
  simp only [slope, atField, Algebra.smul_def]
  ring

def change (h : J → Density J) : Density J → Density J
  | coeff _ => coeff 0
  | coord j => h j
  | plus f g => plus (change h f) (change h g)
  | times f g => plus (times (change h f) g) (times f (change h g))
  | spatial i f => spatial i (change h f)
  | invSqrt f => times (slope (invSqrt f)) (change h f)

def fixed (v : Fields J) : J → Density J := fun j => coeff (v j)

theorem valid_change {z : Fields J} {f : Density J} (hf : Valid z f)
    {h : J → Density J} (hh : ∀ j, Valid z (h j)) : Valid z (change h f) := by
  induction f with
  | coeff => trivial
  | coord j => exact hh j
  | plus _ _ ih ig => exact ⟨ih hf.1,ig hf.2⟩
  | times _ _ ih ig => exact ⟨⟨ih hf.1,hf.2⟩,⟨hf.1,ig hf.2⟩⟩
  | spatial _ _ ih => exact ih hf
  | invSqrt _ ih => exact ⟨⟨trivial,⟨⟨hf,hf⟩,hf⟩⟩,ih hf.1⟩

theorem change_congr (z : Fields J) (f : Density J) (h k : J → Density J)
    (e : ∀ j, atField z (h j) = atField z (k j)) :
    atField z (change h f) = atField z (change k f) := by
  induction f <;> simp [change, atField, *]

theorem commute (z v w : Fields J) (f : Density J) :
    atField z (change (fixed v) (change (fixed w) f)) =
    atField z (change (fixed w) (change (fixed v) f)) := by
  induction f with
  | coeff | coord => rfl
  | plus _ _ ih ij => simp only [change, atField, ih, ij]
  | spatial _ _ ih => simp only [change, atField, ih]
  | times _ _ ih ij => simp only [change, atField, ih, ij]; ring
  | invSqrt _ ih => simp only [change, slope, atField, ih]; ring

def tangent (z : Fields J) : Density J → Fields J →ₗ[ℝ] R
  | coeff _ => 0
  | coord j => LinearMap.proj j
  | plus f g => tangent z f + tangent z g
  | times f g => (Contact.mult (atField z g)).comp (tangent z f) +
      (Contact.mult (atField z f)).comp (tangent z g)
  | spatial i f => (chart.d i).toLinearMap.comp (tangent z f)
  | invSqrt f => (Contact.mult (atField z (slope (invSqrt f)))).comp (tangent z f)

theorem tangent_eq (z v : Fields J) (f : Density J) :
    tangent z f v = atField z (change (fixed v) f) := by
  induction f with
  | coeff | coord => rfl
  | plus _ _ ih ij => rw [tangent, LinearMap.add_apply, ih, ij]; rfl
  | spatial _ _ ih => rw [tangent, LinearMap.comp_apply, ih]; rfl
  | times _ _ ih ij =>
    rw [tangent, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ih, ij]
    simp only [Contact.mult, LinearMap.coe_mk, AddHom.coe_mk, atField, change]
    ring
  | invSqrt _ ih => rw [tangent, LinearMap.comp_apply, ih]; rfl

theorem tangent_local (z : Fields J) (s : R) (f : Density J) :
    Contact.Local (Contact.fieldMult J s) (Contact.mult s) (tangent z f) := by
  induction f with
  | coeff => exact Contact.Local.zero _ _
  | coord j => exact Contact.Local.proj s j
  | plus _ _ h g => exact h.add g
  | times _ _ h g =>
    exact ((Contact.Local.mulLeft s _).comp h).add ((Contact.Local.mulLeft s _).comp g)
  | spatial i _ h => exact (Contact.Local.d s i).comp h
  | invSqrt _ h => exact (Contact.Local.mulLeft s _).comp h

#print axioms valid_change
#print axioms commute
#print axioms tangent_eq
#print axioms tangent_local
end Density
end Wheeler
