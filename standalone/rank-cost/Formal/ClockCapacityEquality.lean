import Formal.ClockCapacityDifference

/-!
Only common shifts within each family can leave an energy unchanged.
The representative touching zero and the last coordinate are unique.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped Arithmetic
variable {n k : ℕ} [NeZero k] (y z : Store n)

theorem agreement (f : Fin k → Fin 28) (c : Constant (block y z f)) :
    (group y f).1 = (group z f).1 := by
  obtain ⟨u,a⟩ := touches (group y f).1
  obtain ⟨v,b⟩ := touches (group z f).1
  have t (j : Fin k) :
      remnant y f j - remnant z f j = remnant y f u - remnant z f u := by
    have e := c j u
    simp only [block,diff,Compressed.entry] at e
    omega
  apply Subtype.ext
  funext i
  apply Fin.ext
  have p := t v
  have q := t i
  unfold remnant at p q
  omega

theorem agree {a : ℝ} (h : a ≠ 0) (e : Compressed.price n a y = Compressed.price n a z) :
    shape y = shape z := by
  obtain ⟨u,v,w,t,r,s⟩ := rigid _ _ _ _ _ _ _ (collision y z h e)
  unfold shape
  rw [agreement y z _ u,agreement y z _ v,agreement y z _ w,agreement y z _ t,
    agreement y z _ r,agreement y z _ s]

theorem record_eq (m : shape y = shape z) (t : extra y = extra z) : record y = record z := by
  refine Sigma.ext m ?_
  have f {a b : ℕ} (w : a=b) (u : Fin a) (v : Fin b) (d : u.val=v.val) : HEq u v := by
    subst b
    exact heq_of_eq (Fin.ext d)
  exact f (congrArg (fun s => space s+1) m) (record y).2 (record z).2 (congrArg Int.toNat t)

theorem necessary {a : ℝ} (h : a ≠ 0) (e : Compressed.price n a y = Compressed.price n a z) :
    record y = record z := by
  have m := agree y z h e
  rw [exact_energy,exact_energy,same_digits y z m,Compressed.decode,Compressed.decode] at e
  have u : units y = units z := by
    have v := mul_left_cancel₀ (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0)) e
    exact Int.cast_injective (add_right_cancel v)
  apply record_eq y z m
  rw [extra,extra,m,u]

theorem classification {a : ℝ} (h : a ≠ 0) :
    Compressed.price n a y = Compressed.price n a z ↔ record y = record z :=
  ⟨necessary y z h,sufficient y z a⟩

end ClockNetwork.Capacity
