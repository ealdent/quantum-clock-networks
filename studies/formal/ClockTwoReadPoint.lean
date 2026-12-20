import Formal.ClockTwoReadGroup

/-!
On each coordinate interpolate one target value and up to r minus one prescribed zeros. The two independent lists of zeros multiply on a product column.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype
variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


theorem point (h : Function.Injective A) (q : r ≤ d) (b : X ∈ group A r z) (k : Bool)
    (u : T ⊆ (group A r z).erase X) (c : T.card < r) :
    ∃ v, op (band d r) v (X k) = 1 ∧ ∀ Y ∈ T, op (band d r) v (Y k) = 0 := by
  let P := insert (key k X) (T.image (key k))
  have a : P.card ≤ r :=
    (card_insert_le _ _).trans (Nat.succ_le_of_lt (card_image_le.trans_lt c))
  obtain ⟨v,g⟩ := BandClock.interpolate q a (fun i => if i = key k X then 1 else 0)
  refine ⟨v,?_,fun Y y => ?_⟩
  · rw [matched b,g _ (mem_insert_self _ _),if_pos rfl]
  obtain ⟨l,p⟩ := mem_erase.mp (u y)
  have n : key k Y ≠ key k X := fun e => l (same p b k h e)
  rw [matched p,g _ (mem_insert_of_mem (mem_image_of_mem _ y)),if_neg n]

theorem tensor (v w : Z → ℂ) (ρ : Mat Z) (x : Bool → Z) :
    op (plain ρ Bool) (Batch.tensor (fun k => if k then v else w)) x =
      op ρ v (x true) * op ρ w (x false) := by
  let u : Bool → Z → ℂ := fun k => if k then v else w
  have b : op (plain ρ Bool) (Batch.tensor u) x =
      ∏ k, op ρ (u k) (x k) := by
    simp only [BinarySign.apply,Batch.plain,Batch.tensor,Fintype.prod_sum,prod_mul_distrib]
  simpa [Fintype.prod_bool,u] using b

theorem partition (m : S.card < 2*r) (b : X ∈ S) :
    ∃ T ⊆ S.erase X, T.card < r ∧ ((S.erase X) \ T).card < r := by
  obtain ⟨T,u,e⟩ := exists_subset_card_eq (min_le_right (r-1) (S.erase X).card)
  rw [card_erase_of_mem b] at e
  refine ⟨T,u,by omega,?_⟩
  rw [card_sdiff_of_subset u,card_erase_of_mem b]
  omega

end ClockNetwork.TwoRead
