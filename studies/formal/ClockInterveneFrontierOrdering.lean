import Formal.ClockInterveneFrontierBoundary

/-! In any ordered spectra, the multiplicity at index (i,j) fits both rectangles and both distances from a corner. Equal spacing attains all four counting bounds simultaneously. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable {a b : ℕ} {h : Fin a → ℝ} {k : Fin b → ℝ}

abbrev Cell (a b : ℕ) := Fin a × Fin b
def lengthAt (x : Cell a b) : ℕ :=
  min (min a b) (min (x.1.val + x.2.val + 1) (a + b - 1 - (x.1.val + x.2.val)))

theorem unique_first (q : Function.Injective k) (h : Fin a → ℝ) {s : ℝ}
    {y z : Cell a b} (u : y ∈ band (sumLaw h k) s) (v : z ∈ band (sumLaw h k) s)
    (e : y.1 = z.1) : y = z := by
  have r := ((mem _ _ _).mp u).trans ((mem _ _ _).mp v).symm
  rw [sumLaw,sumLaw,e] at r
  exact Prod.ext e (q (add_left_cancel r))

theorem unique_second (p : Function.Injective h) (k : Fin b → ℝ) {s : ℝ}
    {y z : Cell a b} (u : y ∈ band (sumLaw h k) s) (v : z ∈ band (sumLaw h k) s)
    (e : y.2 = z.2) : y = z := by
  have r := ((mem _ _ _).mp u).trans ((mem _ _ _).mp v).symm
  rw [sumLaw,sumLaw,e] at r
  exact Prod.ext (p (add_right_cancel r)) e

theorem decreasing (p : StrictMono h) (q : StrictMono k) (x : Cell a b) {y : Cell a b}
    (u : y ∈ band (sumLaw h k) (sumLaw h k x)) :
    (y.1 < x.1 → x.2 < y.2) ∧ (x.1 < y.1 → y.2 < x.2) := by
  have e := (mem _ _ _).mp u
  simp only [sumLaw] at e
  constructor <;> intro t <;> exact q.lt_iff_lt.mp (by linarith [p t])

theorem east_corner (p : StrictMono h) (q : StrictMono k) (x : Cell a b) :
    (band (sumLaw h k) (sumLaw h k x)).card ≤ x.1.val + x.2.val + 1 := by
  let f (y : Cell a b) := if y.1 ≤ x.1 then y.1.val else x.1.val + 1 + y.2.val
  rw [← card_range (x.1.val + x.2.val + 1)]
  apply card_le_card_of_injOn f
  · intro y u
    change y ∈ band _ _ at u
    have b := (decreasing p q x u).2
    simp only [coe_range,Set.mem_Iio,f]
    split <;> omega
  intro y u z v e
  change y ∈ band _ _ at u
  change z ∈ band _ _ at v
  simp only [f] at e
  split_ifs at e
  · exact unique_first q.injective h u v (Fin.ext e)
  · omega
  · omega
  exact unique_second p.injective k u v (Fin.ext (by omega))

theorem west_corner (p : StrictMono h) (q : StrictMono k) (x : Cell a b) :
    (band (sumLaw h k) (sumLaw h k x)).card ≤ a + b - 1 - (x.1.val + x.2.val) := by
  let f (y : Cell a b) := if x.1 ≤ y.1 then y.1.val - x.1.val
    else a - x.1.val + (y.2.val - x.2.val - 1)
  rw [← card_range (a + b - 1 - (x.1.val + x.2.val))]
  apply card_le_card_of_injOn f
  · intro y u
    change y ∈ band _ _ at u
    have t := (decreasing p q x u).1
    simp only [coe_range,Set.mem_Iio,f]
    split <;> omega
  intro y u z v e
  change y ∈ band _ _ at u
  change z ∈ band _ _ at v
  have r := (decreasing p q x u).1
  have t := (decreasing p q x v).1
  simp only [f] at e
  split_ifs at e
  · exact unique_first q.injective h u v (Fin.ext (by omega))
  · omega
  · omega
  exact unique_second p.injective k u v (Fin.ext (by omega))

theorem size_limit (p : StrictMono h) (q : StrictMono k) (x : Cell a b) :
    (band (sumLaw h k) (sumLaw h k x)).card ≤ lengthAt x := by
  refine le_min (le_min ?_ ?_) (le_min (east_corner p q x) (west_corner p q x))
  · conv_rhs => rw [← Fintype.card_fin a,← card_univ]
    exact card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      (fun _ u _ v => unique_first q.injective h u v)
  conv_rhs => rw [← Fintype.card_fin b,← card_univ]
  exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    (fun _ u _ v => unique_second p.injective k u v)
end Frontier

end ClockNetwork.Intervene.Visibility
