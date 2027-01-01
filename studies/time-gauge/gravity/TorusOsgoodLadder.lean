import TorusOsgoodMultiply

/-! # Lowering identities on bounded symbol times arbitrary Fock inputs -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)


omit [Fintype κ] in
theorem ground_ann (i : κ) (ν : Multiset κ) :
    annihilate i (hermite 0 ν) = (fun _ => 0) := by
  rw [ann_hermite]
  simp

structure Lowers (i : κ) (f a : Envelope κ) : Prop where
  fst : First f.val
  eq : ∀ z, annihilate i f.val z = a.val z

variable {i : κ} {f a : Envelope κ}

theorem Lowers.basis (h : Lowers i f a) (r : Row κ) (ν : Multiset κ) :
    a.level r (AntiWick.basis κ ν) =
    (step i r.1:ℂ) * f.level (bump i r) (AntiWick.basis κ ν) := by
  have base (u : Envelope κ) : ∀ᵐ z ∂law κ,
      u.mult (AntiWick.basis κ ν) z = hermite 0 ν z * u.val z := by
    filter_upwards [u.mult_ae (AntiWick.basis κ ν),mode_ae ν] with z hz hm
    rw [hz,analyze_basis,hm,hermite_zero,mul_comm]
  have ed : annihilate i (fun z => hermite 0 ν z * f.val z) =
      fun z => hermite 0 ν z * a.val z := by
    have q := ground_ann i ν
    have k := h.eq
    unfold annihilate at *
    rw [partialZ_mul (hermite_pol _ _).lines h.fst.lines,q]
    simp [k]
  rw [Envelope.level,Envelope.level,amplitude_inner _ _ (base a),amplitude_inner _ _ (base f),
    ← ed,lowering _ _ (h.fst.left (hermite_pol _ _))]

theorem Lowers.level (h : Lowers i f a) (r : Row κ) (x : Fock κ) :
    a.level r x = (step i r.1:ℂ) * f.level (bump i r) x := by
  have e (u : Envelope κ) (s : Row κ) :
      HasSum (fun ν => (AntiWick.basis κ).repr x ν * u.level s (AntiWick.basis κ ν)) (u.level s x) := by
    have q := (innerSL ℂ (gaussKet s)).hasSum
      (u.mult.hasSum ((AntiWick.basis κ).hasSum_repr x))
    refine q.congr_fun fun ν => ?_
    rw [map_smul,map_smul]
    rfl
  refine (e a r).unique (((e f (bump i r)).mul_left (step i r.1:ℂ)).congr_fun fun ν => ?_)
  rw [h.basis]
  ring

/-- The two derivative orders are distinct in the low Hessian sum. -/
structure Symbol2 (κ : Type) [DecidableEq κ] extends Probe κ where
  grad : κ → Envelope κ
  hess : κ → κ → Envelope κ
  first : ∀ i, Lowers i toProbe.env (grad i)
  second : ∀ i j, Lowers j (grad i) (hess i j)

theorem Symbol2.one (F : Symbol2 κ) (i : κ) (r : Row κ) (x : Fock κ) :
    (F.grad i).level r x = (step i r.1:ℂ) * F.env.level (bump i r) x :=
  (F.first i).level r x

theorem Symbol2.two (F : Symbol2 κ) (i j : κ) (r : Row κ) (x : Fock κ) :
    (F.hess i j).level r x = (step j r.1:ℂ) * ((step i (bump j r).1:ℂ) *
      F.env.level (bump i (bump j r)) x) := by
  rw [(F.second i j).level,F.one]

#print axioms Lowers.level
#print axioms Symbol2.two
end ADM.Quantum.Osgood
