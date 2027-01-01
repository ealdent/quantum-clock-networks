import TorusCanonicalTidalTransfer

/-! From canonical metric and momentum operators to the linearized electric
and magnetic components of the spacetime Weyl tensor. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open AntiWick.Infinite (Space neutral)
open TorusSpace (Point)
open LatticeTT (freq pol turn)
open ADM.Slice.WaveSharp (angle)
variable {A : Finset Site} {x : Space} {δ : ℝ}

open TorusSpace (eval)

/-- The canonical formula for an unsmeared conformal component of a single
real mode, using the physical metric and momentum variables. -/
def component (c τ : ℝ) (i : Site) (r : ℝ) (y : Point) (u : Slot) (X P : ℝ) : ℝ :=
  match u with
  | .E l m => (siteFreq i ^ 2 * X / 2 + hubble c * P / size c τ) *
      eval y (LocalHessian.sine i.1.val r) * pol i.1.val i.2 l m
  | .B l m => P / size c τ ^ 2 * eval y (LocalHessian.cosine i.1.val r) *
      turn i.1.val (pol i.1.val i.2) l m

theorem component_eq (c τ : ℝ) (i : Site) (r : ℝ) (y : Point) (u : Slot) (Q P : ℝ) :
    let f := Mode.unitSolution c (siteFreq i) (siteFreq_pos i) Q P
    component c τ i r y u (f.x τ) (f.p τ) =
      Mode.read c (TensorForm.forward_ne i.1.property) i.2 u τ y r Q P := by
  have hk := TensorForm.forward_ne i.1.property
  have hl := LatticeTT.pol_tt hk i.2
  cases u with
  | E l m =>
    dsimp only [Mode.read]
    rw [Mode.electric_canonical _ hl]
    rfl
  | B l m =>
    dsimp only [Mode.read]
    rw [Mode.magnetic_canonical _ hl]
    rfl

theorem component_linear (c τ : ℝ) (i : Site) (r : ℝ) (y : Point) (u : Slot) (X P : ℝ) :
    component c τ i r y u X P =
      component c τ i r y u 1 0 * X + component c τ i r y u 0 1 * P := by
  cases u <;> simp only [component] <;> ring

/-- Corresponding operator linear in the instantaneous canonical data. -/
def field (β : ScaleTT.Frame) (c τ : ℝ) (i : Site) (j : Fin 2) (y : Point)
    (u : Slot) (x : Space) : Space :=
  (component c τ i (TensorForm.shift j) y u 1 0 : ℂ) • physicalX β i j x +
    (component c τ i (TensorForm.shift j) y u 0 1 : ℂ) • physicalP β i j x

def standingField (h : ℝ) (i : Site) (j : Fin 2) (F : Mode.Quadratures) (x : Space) :
    Space := linear h i j (F (TensorForm.shift j) 1 0) (F (TensorForm.shift j) 0 1) x

theorem field_transfer (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (hi : i ∈ A)
    (j : Fin 2) (y : Point) (u : Slot) (hx : regular x) :
    let U := model s c t A
    let τ := proper s c t
    field β c τ i j y u (U x) = U (standingField β.hbar i j
      (Mode.read c (TensorForm.forward_ne i.1.property) i.2 u τ y) x) := by
  obtain ⟨hx',hp'⟩ := transfer hb hc t hi j hx
  dsimp only [field,standingField]
  rw [hx',hp',← map_smul,← map_smul,← map_add]
  apply congrArg (model s c t A)
  rw [← component_eq _ _ i _ _ _ 1 0,← component_eq _ _ i _ _ _ 0 1]
  conv_rhs =>
    arg 4
    rw [component_linear]
  conv_rhs =>
    arg 5
    rw [component_linear]
  simp only [linear,Complex.ofReal_add,Complex.ofReal_mul]
  module

#print axioms component_eq
#print axioms field_transfer
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
