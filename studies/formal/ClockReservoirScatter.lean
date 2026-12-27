import Formal.ClockReservoirProfile

/-!
Embed a finite function into a larger coordinate set,
extending by zero. Product embeddings preserve tensor
products exactly, also at missing boundary points.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y ↪ Z)
open scoped ComplexConjugate

def scatter : Offset.Map Y Z where
  toFun u z := ∑ y, if e y = z then u y else 0
  map_add' u v := by
    funext z
    rw [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' a u := by
    funext z
    rw [Pi.smul_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

omit [Fintype Z] in
theorem inserted (u : Y → ℂ) (y : Y) : scatter e u (e y) = u y := by
  change (∑ i, if e i = e y then u i else 0) = u y
  rw [sum_eq_single y]
  · simp
  · intro i _ h; rw [if_neg (e.injective.ne h)]
  simp

theorem pushed (u : Y → ℂ) (v : Z → ℂ) :
    dot (scatter e u) v = dot u (fun y => v (e y)) := by
  simp only [dot,scatter,LinearMap.coe_mk,AddHom.coe_mk,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (e i)]
  · simp
  · intro z _ h; simp [Ne.symm h]
  simp

theorem scatter_iso (u : Y → ℂ) : weight (scatter e u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,pushed]
  simp only [inserted,dot_self]

variable {I : Type} [Fintype I] (f : I → Y ↪ Z)
def bundle : (I → Y) ↪ (I → Z) where
  toFun a i := f i (a i)
  inj' _ _ h := funext fun i => (f i).injective (congrFun h i)

omit [Fintype Z] in
theorem tensor_scatter [DecidableEq I] (v : I → Y → ℂ) :
    scatter (bundle f) (tensor v) = tensor fun i => scatter (f i) (v i) := by
  funext z
  simp only [scatter,LinearMap.coe_mk,AddHom.coe_mk,tensor]
  rw [Fintype.prod_sum (fun i x => if f i x = z i then v i x else 0)]
  refine sum_congr rfl fun y _ => ?_
  split
  next a =>
    exact prod_congr rfl fun i _ => (if_pos (congrFun a i : f i (y i) = z i)).symm
  next a =>
    obtain ⟨i,h⟩ := not_forall.mp (mt funext a)
    exact (prod_eq_zero (mem_univ i) (if_neg h)).symm

end ClockNetwork.Reservoir
