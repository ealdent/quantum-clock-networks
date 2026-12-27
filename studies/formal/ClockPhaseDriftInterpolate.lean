import Formal.ClockPhaseDriftSample

/-!
A forbidden probability will translate to a list of
linear zeroes. Use the square Vandermonde matrix to pass
from sample vectors to arbitrary frequency multipliers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


theorem interpolate (h : ExchangeRead.Short F s) (g : ℝ → ℂ) :
    ∃ c : Fin (bins F).card → ℂ, ∀ i,
      (∑ k, c k * spin (F i * sample s k)) = g (F i) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (bins F))).symm
  let t := fun i => spin (2*(e i).val*s)
  have b : Function.Injective t := fun i j a =>
    e.injective (Subtype.ext (distinct h (e i).property (e j).property a))
  let V := Matrix.vandermonde t
  have u : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr b
  obtain ⟨c,r⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr u))
    (fun k => g (e k).val)
  refine ⟨c,fun i => ?_⟩
  have a := congrFun r (e.symm ⟨F i,mem_image_of_mem _ (mem_univ i)⟩)
  simp only [V,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,t,Equiv.apply_symm_apply] at a
  refine Eq.trans ?_ a
  apply sum_congr rfl
  intro k _
  rw [mul_comm,ToneRead.power,sample]
  congr 2
  ring

theorem sweep (h : ExchangeRead.Short F s)
    (a : ∀ k : Fin (bins F).card, T (fun i => spin (F i * sample s k) * v i) = 0)
    (g : ℝ → ℂ) : T (fun i => g (F i) * v i) = 0 := by
  obtain ⟨c,r⟩ := interpolate h g
  have d : (fun i => g (F i) * v i) =
      ∑ k, c k • (fun i => spin (F i * sample s k) * v i) := by
    funext i
    simp only [← r i,sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [d,map_sum]
  exact sum_eq_zero fun k _ => by rw [map_smul,a,smul_zero]

theorem cover (h : ExchangeRead.Short F s)
    (a : ∀ k : Fin (bins F).card, T (fun i => spin (F i * sample s k) * v i) = 0)
    (e : ∀ i j, v i ≠ 0 → v j ≠ 0 → F i = F j → d i = d j) :
    T (fun i => d i * v i) = 0 := by
  let g := fun x => if b : ∃ i, v i ≠ 0 ∧ F i = x then d b.choose else 0
  have r : (fun i => d i * v i) = fun i => g (F i) * v i := by
    funext i
    by_cases u : v i = 0
    · simp [u]
    have b : ∃ j, v j ≠ 0 ∧ F j = F i := ⟨i,u,rfl⟩
    simp only [g,dif_pos b,e b.choose i b.choose_spec.1 u b.choose_spec.2]
  rw [r]
  exact sweep h a g

end ClockNetwork.PhaseDrift
