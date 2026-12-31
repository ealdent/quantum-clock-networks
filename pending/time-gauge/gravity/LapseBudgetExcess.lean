import LapseBudgetVector

/-! # Summable overshoots on all twelve real tests suffice -/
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

/-- Six real lapses paired with either the sine or cosine marks. -/
abbrev Test := Axis × Bool × Bool

def advance (w : Waves 3 S) (i : Test) := if i.2.1 then w.C i.1 else w.S₁ i.1

def labelAt (w : Waves 3 S) (i : Test) (k : Mode) := if i.2.2 then w.c k else w.s k

def excess (w : Waves 3 S) (out : S → S → E) (i : Test) (A : ℝ) (k : Mode) :=
  max (charge k^2 * ‖out (advance w i) (labelAt w i k)‖^2 - A*cost (height k)) 0

theorem listed {N q : S} (hn : N = w.C i ∨ N = w.S₁ i) (hq : Study.Mode w k q) :
    ∃ j : Test, advance w j = N ∧ labelAt w j k = q := by
  rcases hn with rfl | rfl <;> rcases hq with rfl | rfl
  · exact ⟨(i,true,true),rfl,rfl⟩
  · exact ⟨(i,true,false),rfl,rfl⟩
  · exact ⟨(i,false,true),rfl,rfl⟩
  exact ⟨(i,false,false),rfl,rfl⟩

omit [InnerProductSpace ℂ E] in
theorem combine (h : ∀ i : Test, ∃ a : ℝ, Summable (excess w out i a)) :
    ∃ A : ℝ, ∃ f : Mode → ℝ, 0 ≤ A ∧ (∀ k, 0 ≤ f k) ∧ Summable f ∧ VectorGrowth w out A f := by
  classical
  choose a ha using h
  let A := ∑ i, |a i|
  let f k := ∑ i, excess w out i (a i) k
  have h0 (i : Test) (k : Mode) : 0 ≤ excess w out i (a i) k := le_max_right _ _
  refine ⟨A,f,Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun k => Finset.sum_nonneg fun i _ => h0 i k,
    summable_sum (f:=fun i => excess w out i (a i)) (fun i _ => ha i),?_⟩
  intro k i N hn q hq
  obtain ⟨j,rfl,rfl⟩ := listed hn hq
  have hA : a j ≤ A := (le_abs_self _).trans (Finset.single_le_sum
    (f:=fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hf : excess w out j (a j) k ≤ f k := Finset.single_le_sum
    (f:=fun i => excess w out i (a i) k) (fun i _ => h0 i k) (Finset.mem_univ j)
  rw [excess] at hf
  linarith only [(le_max_left _ _).trans hf,mul_le_mul_of_nonneg_right hA (cost_pos (height_pos k)).le]
#print axioms listed
#print axioms combine

end ADM.LapseShell.Budget
