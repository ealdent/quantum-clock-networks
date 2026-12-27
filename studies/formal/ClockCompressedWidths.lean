import Formal.ClockCompressedShapes

/-!
Reinsert the common height to count all positions. Every additional
unit of slack corresponds to a tuple translated up at least once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

abbrev Pack (n k : ℕ) := (x : Flat n k) × Fin (widthOf x + 1)
variable {n k : ℕ}
def insertHeight (x : Pack n k) : Row n k := fun i =>
  ⟨(x.1.val i).val + x.2.val, by have := slack x.1 i; have := x.2.isLt;omega⟩

theorem unique (x y : Pack n k) (e : ∀ i,
    (x.1.val i).val + x.2.val = (y.1.val i).val + y.2.val) : x = y := by
  obtain ⟨i,hi⟩ := touches x.1
  obtain ⟨j,hj⟩ := touches y.1
  have he : x.2.val = y.2.val := by have := e i;have := e j; omega
  have g : x.1 = y.1 := by
    apply Subtype.ext
    funext a
    apply Fin.ext
    have := e a
    omega
  cases x
  cases y
  cases g
  exact congrArg (Sigma.mk _) (Fin.ext he)

variable [NeZero k]
theorem fill : Function.Surjective (insertHeight (n:=n) (k:=k)) := by
  intro y
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => (y j).val) univ_nonempty
  let x : Flat n k := ⟨fun j => ⟨(y j).val-(y i).val,by have := (y j).isLt;omega⟩,
    fun h => by simpa using h i⟩
  have e (j : Fin k) : (x.val j).val + (y i).val = (y j).val :=
    Nat.sub_add_cancel (hi j (mem_univ _))
  have t := fits x (y i).val (fun j => (e j).trans_lt (y j).isLt)
  exact ⟨⟨x,⟨_,Nat.lt_succ_of_le t⟩⟩,funext fun j => Fin.ext (e j)⟩

def coordinates (n k : ℕ) [NeZero k] : Pack n k ≃ Row n k :=
  Equiv.ofBijective insertHeight ⟨fun x y h => unique x y
    (fun i => congrArg Fin.val (congrFun h i)),fill⟩

theorem total_width (n k : ℕ) [NeZero k] :
    ∑ x : Flat n k, widthOf x = (n-1)^k := by
  have e := Fintype.card_congr (coordinates n k)
  simp only [Pack,Fintype.card_sigma,Fintype.card_fin,Row,Fintype.card_fun,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,count,ways] at e
  have h : (n-1)^k ≤ n^k := Nat.pow_le_pow_left (by omega) _
  omega

end ClockNetwork.Compressed
