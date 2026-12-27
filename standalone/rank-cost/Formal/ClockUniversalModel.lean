import Formal.ClockUniversalBasis

/-!
Hold one observable, reference and coupling fixed across
a list of private interventions. Vary a single dial at a
time, with the other dial at zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
structure Model (d : ℕ) [NeZero d] (X Y : Type) [Fintype X] [Fintype Y] where
  A : Family (ZMod d) X
  B : Family (ZMod d) X
  free : Operator (Device d X)
  energy : ℝ
  preserves : Conserving A B free energy
  ref : Operator Y
  herm : SymmetricOp ref
  a : ℝ
  active : a ≠ 0

variable (d : ℕ) [NeZero d]
def model {G : Operator X} {δ : ℝ} (P : Pair G δ) (s : SymmetricOp G)
    (R : Operator Y) (t : SymmetricOp R) (a : ℝ) (g : a ≠ 0) :
    Model d (Bank d X) Y :=
  ⟨left P d,right P d,deviceEnergy G d,Register.total d δ,conserves P s d,R,t,a,g⟩

variable {d : ℕ} [NeZero d]
variable (L : Model d X Y) (T : Operator (Space d X × Y))
def jointLaw (φ ψ : Source d) :=
  joined (Offset.joint L.A L.B φ ψ L.free L.a) L.ref
def branchLaw (i : Bool) (φ : Source d) :=
  if i then jointLaw L φ (Meter.ket 0) else jointLaw L (Meter.ket 0) φ

def Sharp := ∀ i x, Commute (branchLaw L i (Meter.ket x)) T
def Coherent := ∀ i, Commute (branchLaw L i (Offset.flat d)) T

theorem law_herm (φ ψ : Source d) : SymmetricOp (jointLaw L φ ψ) :=
  joined_sym _ _ (joint_sym _ _ _ _ _ _ L.preserves.herm) L.herm

theorem base (s : Sharp L T) : Commute (jointLaw L (Meter.ket 0) (Meter.ket 0)) T :=
  s true 0

def change (i : Bool) (φ ψ : Source d) : Operator (Space d X × Y) :=
  joined (sourceTerm i φ - sourceTerm i ψ) 0

theorem change_herm (i : Bool) (φ ψ : Source d) :
    SymmetricOp (change (X:=X) (Y:=Y) i φ ψ) := by
  apply joined_sym _ _ _ zero_sym
  intro u v
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Selection.dot_sub_l,Selection.dot_sub_r]
  simp only [sourceTerm,gram_sym _ u v]

theorem subtract (i : Bool) (φ ψ : Source d) :
    branchLaw L i φ - branchLaw L i ψ =
      (L.a:ℂ) • change (X:=X) (Y:=Y) i φ ψ := by
  apply LinearMap.ext
  intro u
  funext t
  cases i <;>
    simp only [branchLaw,Bool.false_eq_true,if_false,if_true,jointLaw,Offset.joint,Offset.law,
      change,joined,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.zero_apply,Pi.zero_apply,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul] <;> ring

theorem subtract_commutes (i : Bool) (φ ψ : Source d)
    (u : Commute (branchLaw L i φ) T) (v : Commute (branchLaw L i ψ) T) :
    Commute (change i φ ψ) T := by
  have h := u.sub_left v
  rw [subtract] at h
  apply LinearMap.ext
  intro w
  have b := commute_apply _ _ h w
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul] at b
  exact smul_right_injective _ (by exact_mod_cast L.active : (L.a:ℂ) ≠ 0) b

end ClockNetwork.Universal
