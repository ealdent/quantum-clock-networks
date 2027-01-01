import LapseBudgetClash

/-! # Exclusion through squared mode growth of degree seven -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}
variable {S : Type} [CommRing S] {w : Waves 3 S} {t : Study S E}
variable {g : Mode → ℝ} {out : S → S → E}

/-- Square-summable test fields may be probed by quite singular vectors.
    Order 7/2 in the mode number can still be excluded. -/
theorem vector_clash {R : ℝ} (hm : (t.table w).Mass 0) (hb : 0 < b)
    (hc : (t.table w).Contact b) (hR : t.Bounded w R) (hl : t.Local w)
    (ha : 0 ≤ A) (hs : 0 ≤ C)
    (ho : ∀ k i N, N = w.C i ∨ N = w.S₁ i → ∀ q, Study.Mode w k q →
      ‖out N q‖^2 ≤ A * height k^7)
    (hd : ∀ k i N, N = w.C i ∨ N = w.S₁ i →
      ∀ p q, Study.Mode w (next k i) p → Study.Mode w k q →
      |t.form N p q - realPair (t.F p t.ψ.val) (out N q)| ≤ C * height k^2) : False := by
  refine clash (out:=out) hm hb hc hR hl ha hs (f:=fun _ => 0) (g:=fun _ => 0) (fun _ => le_rfl)
    (fun _ => le_rfl) summable_zero summable_zero ?_ ?_
  · intro k i N hn q hq
    refine (mul_le_mul_of_nonneg_left (ho k i N hn q hq) (sq_nonneg (charge k))).trans_eq ?_
    rw [mul_left_comm,charge_seven,add_zero]
  intro k i N hn p q hp hq
  refine (mul_le_mul_of_nonneg_left (hd k i N hn p q hp hq) (charge_pos k).le).trans_eq ?_
  rw [mul_left_comm,charge_cost,add_zero]

#print axioms vector_clash

end ADM.LapseShell.Budget
