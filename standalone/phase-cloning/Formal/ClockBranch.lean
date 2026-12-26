import Formal.ClockOptions

/-!
Sum out a choice on a single transition. The spectator product has unit
norm. A write costs exactly the squared distance to the prescribed
branch amplitude. A slide pays the ordinary squared difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (h : Program.Field (ZMod n)) (u : Psi n q)

def totalEdge (z w : Basis n q) :=
  ∑ p, Laplacian.edge (Wall.Bond (table p)) (encode h q u p) z w

variable {z w : Basis n q} {i : ZMod n}

omit [NeZero q] in
theorem edge_symm (z w : Basis n q) : totalEdge h u z w = totalEdge h u w z := by
  refine sum_congr rfl fun p _ => ?_
  have r : Wall.Bond (table p) z w ↔ Wall.Bond (table p) w z :=
    ⟨Wall.Bond.symm,Wall.Bond.symm⟩
  rw [Laplacian.edge,Laplacian.edge]
  simp only [r,← neg_sub (encode h q u p z) (encode h q u p w),Complex.normSq_neg]

omit [NeZero q] in
theorem travel (d : Drift z w) :
    totalEdge h u z w = Complex.normSq (u z - u w) := by
  have k (p : ZMod n → Bool) : Wall.Bond (table p) z w := .inr d
  unfold totalEdge
  simp only [Laplacian.edge,if_pos (k _)]
  change ∑ p, Complex.normSq (init (aux h z.2) p * u z - init (aux h w.2) p * u w) = _
  simp only [d.1,← mul_sub,map_mul,← sum_mul]
  change weight (init _) * _ = _
  rw [init_unit,one_mul]

omit [NeZero q] in
theorem branch (a : Rise z w i) :
    totalEdge h u z w = Complex.normSq (h.amp i (coin w.2 i) * u z - u w) := by
  let r := h.amp i (coin w.2 i) * u z - u w
  have k : totalEdge h u z w = ∑ p, Complex.normSq (init (aux h w.2) p * r) := by
    refine sum_congr rfl fun p _ => ?_
    rw [Laplacian.edge]
    by_cases b : p i = coin w.2 i
    · rw [if_pos (a.at_bit.mpr b)]
      change Complex.normSq (init (aux h z.2) p * u z - init (aux h w.2) p * u w) = _
      have m : Move (table p) i z.2 w.2 := (move_iff a.2.1).mpr b
      rw [local_amp h m,mul_assoc,← mul_sub]
    have m : ¬ Match w.2 p := fun s => b (s i a.2.1.on)
    rw [if_neg (mt a.at_bit.mp b),incompatible h m,zero_mul,map_zero]
  rw [k]
  simp only [map_mul,← sum_mul]
  change weight (init _) * _ = _
  rw [init_unit,one_mul]

end ClockNetwork.Fresh
