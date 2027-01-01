import LapseBudgetExcess

/-! # One fixed real lapse and one real quadrature must exceed the critical growth -/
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

def Singular (w : Waves 3 S) (out : S → S → E) : Prop :=
  ∃ i : Test, ∀ A : ℝ, ¬ Summable (excess w out i A)

theorem singular {R : ℝ} (hm : (t.table w).Mass 0) (hb : 0 < b)
    (hc : (t.table w).Contact b) (hR : t.Bounded w R) (hl : t.Local w)
    (hs : 0 ≤ C) (hg : ∀ k, 0 ≤ g k) (hg' : Summable g)
    (hd : Discrepancy t w out C g) : Singular w out := by
  by_contra h
  unfold Singular at h
  push Not at h
  obtain ⟨A,f,ha,hf,hf',ho⟩ := combine h
  exact clash hm hb hc hR hl ha hs hf hg hf' hg' ho hd

/-- The spatial bracket is tested only on individual real trigonometric
    insertions. Equality for arbitrary superpositions is unnecessary. -/
def Implements (t : Study S E) (w : Waves 3 S) (out : S → S → E) :=
  ∀ (k : Mode) (i : Axis) (N : S), N = w.C i ∨ N = w.S₁ i →
    ∀ p q, Study.Mode w (next k i) p → Study.Mode w k q →
    t.form N p q = realPair (t.F p t.ψ.val) (out N q)

theorem Implements.singular {R : ℝ} (h : Implements t w out) (hm : (t.table w).Mass 0)
    (hb : 0 < b) (hc : (t.table w).Contact b) (hR : t.Bounded w R) (hl : t.Local w) :
    Singular w out := by
  apply Budget.singular hm hb hc hR hl (C:=0) (g:=fun _ => 0) le_rfl (fun _ => le_rfl)
    summable_zero
  intro k i N hn p q hp hq
  rw [h k i N hn p q hp hq,sub_self,abs_zero,mul_zero,zero_mul,zero_add]

omit [InnerProductSpace ℂ E] in
theorem Singular.sobolev (h : Singular w out) :
    ∃ i : Test, ¬ Summable (fun k =>
      ‖out (advance w i) (labelAt w i k)‖^2 / height k^10) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun hs => hi 0 ?_⟩
  apply hs.congr
  intro k
  simp only [excess,zero_mul,sub_zero,charge_ten,
    max_eq_left (by have := height_pos k; positivity :
      0 ≤ 1 / height k ^ 10 * ‖out (advance w i) (labelAt w i k)‖^2)]
  ring
#print axioms singular
#print axioms Implements.singular
#print axioms Singular.sobolev

end ADM.LapseShell.Budget
