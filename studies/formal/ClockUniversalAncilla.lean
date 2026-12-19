import Formal.ClockUniversalFactor

/-!
Compress a physical test to the reference by fixing
one initial cell. Conservation forces each diagonal block
to commute with the reference Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Selection
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (p : Choice d)
def attachRef : Offset.Map Y (Space d X × Y) where
  toFun := col L p start
  map_add' r s := by funext z;simp [col,product,mul_add]
  map_smul' a r := by funext z;simp [col,product,mul_left_comm]

def response := pullback (attachRef L p) T

theorem reads (r s : Y → ℂ) :
    dot r (response L T p s) = entry L T p p start start r s :=
  pull_form ..

theorem responds (e : Effect T) : Effect (response L T p) := by
  apply pulled_effect _ _ _ e
  intro u
  change weight (product (cell L.A L.B p start) u) = _
  rw [mass_product,show weight (cell L.A L.B p start) = 1 from
    Complex.ofReal_injective (by rw [← dot_self,pair_cell,if_pos ⟨rfl,rfl,Or.inl rfl⟩,
      Complex.ofReal_one]),one_mul]

include d2 t
theorem reference_only : Commute L.ref (response L T p) := by
  apply LinearMap.ext
  intro s
  apply Apparatus.equal
  intro r
  apply congrArg Complex.re
  rw [Module.End.mul_apply,Module.End.mul_apply,L.herm,reads,reads]
  have f := transfer (law_herm L _ _) (base L T t) (col L p start r) (col L p start s)
  rw [extended _ _ _ _ (Or.inl rfl),extended _ _ _ _ (Or.inl rfl),
    dot_plus,dot_plus,dot_scale_l,dot_scale_l,graph_left,map_add,map_add,map_smul,map_smul,
    dot_add_r,dot_add_r,dot_scale_r,dot_scale_r,graph_right,Complex.conj_ofReal] at f
  have e : (starRingEnd ℂ) (diagonal L p start) = diagonal L p start := by
    simp [diagonal]
  rw [e,row_zero,row_zero] at f
  rw [cross d2 L T t p p r s onlyA start (Or.inl rfl) (Or.inl rfl) (by decide),
    cross d2 L T t p p r s onlyB start (Or.inl rfl) (Or.inl rfl) (by decide),
    cross d2 L T t p p r s start onlyA (Or.inl rfl) (Or.inl rfl) (by decide),
    cross d2 L T t p p r s start onlyB (Or.inl rfl) (Or.inl rfl) (by decide)] at f
  exact add_left_cancel f

end ClockNetwork.Universal
