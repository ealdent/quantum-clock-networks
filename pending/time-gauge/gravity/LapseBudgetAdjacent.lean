import LapseBudgetWard

/-! # Charge a spatial vector only against the neighboring position mark -/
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

def adjacent (t : Study S E) (w : Waves 3 S) (k : Mode) :=
  ∑ i, power ((t.table w).mark (next k i))

theorem adjacent_pos (t : Study S E) (w : Waves 3 S) (k : Mode) :
    0 ≤ adjacent t w k := Finset.sum_nonneg fun _ _ => power_nonneg _

theorem adjacent_sum (hm : (t.table w).Mass 0) : Summable (adjacent t w) :=
  summable_sum (f:=fun i k => power ((t.table w).mark (next k i)))
    (fun i _ => (mass_zero_iff.mp hm).comp_injective (inject i))

theorem edge_piece (ho : VectorGrowth w out A f) (hd : Discrepancy t w out C g)
    {N p q : S} (hn : N = w.C i ∨ N = w.S₁ i)
    (hp : Study.Mode w (next k i) p) (hq : Study.Mode w k q) :
    charge k * |t.form N p q| ≤
      (A+C)*cost (height k)+(f k+g k+adjacent t w k) := by
  have h₁ := weighted_inner (t.F p t.ψ.val) (out N q) k
  have h₂ := ho k i N hn q hq
  have h₃ := hd k i N hn p q hp hq
  have h₄ : ‖t.F p t.ψ.val‖^2 ≤ adjacent t w k :=
    (marked hp).trans (Finset.single_le_sum
      (f:=fun j => power ((t.table w).mark (next k j))) (fun _ _ => power_nonneg _) (Finset.mem_univ i))
  have h₅ := abs_add_le (t.form N p q - realPair (t.F p t.ψ.val) (out N q))
    (realPair (t.F p t.ψ.val) (out N q))
  rw [sub_add_cancel] at h₅
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₅ (charge_pos k).le]

theorem edge_sum (ho : VectorGrowth w out A f) (hd : Discrepancy t w out C g)
    (k : Mode) (i : Axis) :
    charge k * (t.table w).skew k i ≤
      4*(A+C)*cost (height k)+4*(f k+g k+adjacent t w k) := by
  have he (p q N : S) (hn : N = w.C i ∨ N = w.S₁ i)
      (hp : Study.Mode w (next k i) p) (hq : Study.Mode w k q) :=
    abs_le.mp (show |charge k*t.form N p q| ≤
      (A+C)*cost (height k)+(f k+g k+adjacent t w k) from by
      rw [abs_mul,abs_of_pos (charge_pos k)]
      exact edge_piece ho hd hn hp hq)
  have hc p q := he p q (w.C i) (.inl rfl)
  have hs p q := he p q (w.S₁ i) (.inr rfl)
  rw [Study.skew_eq]
  linarith only [(hc _ _ (.inl rfl) (.inl rfl)).2,(hc _ _ (.inr rfl) (.inr rfl)).2,
    (hs _ _ (.inr rfl) (.inl rfl)).2,(hs _ _ (.inl rfl) (.inr rfl)).1]
#print axioms adjacent_pos
#print axioms adjacent_sum
#print axioms edge_piece
#print axioms edge_sum

end ADM.LapseShell.Budget
