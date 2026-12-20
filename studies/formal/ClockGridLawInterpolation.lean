import Formal.ClockTwinMinimumResult

/-!
Ordinary interpolation on the union of two finite complex supports. Repeated or unoccupied nodes do not require a separate nondegeneracy assumption.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave mass center mean)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

variable {a : X → ℂ} {b : Y → ℂ}

def moment (p : X → ℂ) (Z : X → ℂ) (k : ℕ) := ∑ i, p i * Z i ^ k

def Same (p : X → ℂ) (Z : X → ℂ) (q : Y → ℂ) (W : Y → ℂ) :=
  ∀ F : ℂ → ℂ, ∑ i, p i * F (Z i) = ∑ j, q j * F (W j)

theorem polynomial (s : Finset ℂ) (F : ℂ → ℂ) :
    ∃ c : Fin s.card → ℂ, ∀ a ∈ s, F a = ∑ j : Fin s.card, a ^ j.val * c j := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z := fun i => (e i).val
  let V := Matrix.vandermonde z
  have b : Function.Injective z := fun _ _ a => e.injective (Subtype.ext a)
  have h : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr b
  obtain ⟨c,g⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr h)) (fun k => F (z k))
  refine ⟨c,fun a p => ?_⟩
  have w := congrFun g (e.symm ⟨a,p⟩)
  simpa only [V,z,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,e.apply_symm_apply]
    using w.symm

theorem evaluate {s : Finset ℂ} {F : ℂ → ℂ} (p : X → ℂ)
    (c : Fin s.card → ℂ) (h : ∀ a ∈ s, F a = ∑ j : Fin s.card, a ^ j.val * c j)
    (a : ∀ i, Z i ∈ s) :
    ∑ i, p i * F (Z i) = ∑ j : Fin s.card, moment p Z j.val * c j := by
  simp only [h _ (a _),mul_sum,moment,sum_mul,mul_assoc]
  exact sum_comm

theorem recover (r : Fintype.card X + Fintype.card Y ≤ n)
    (e : ∀ j < n, moment a Z j = moment b W j) : Same a Z b W := by
  intro F
  let s := univ.image Z ∪ univ.image W
  have size : s.card ≤ n := (card_union_le _ _).trans ((Nat.add_le_add
    (show (univ.image Z).card ≤ Fintype.card X by simpa using card_image_le (s:=univ) (f:=Z))
    (show (univ.image W).card ≤ Fintype.card Y by simpa using card_image_le (s:=univ) (f:=W))).trans r)
  obtain ⟨c,h⟩ := polynomial s F
  rw [evaluate a c h (fun i => mem_union_left _ (mem_image_of_mem Z (mem_univ i))),
    evaluate b c h (fun j => mem_union_right _ (mem_image_of_mem W (mem_univ j)))]
  exact sum_congr rfl fun i _ => by rw [e _ (i.isLt.trans_le size)]

end ClockNetwork.GridLaw
