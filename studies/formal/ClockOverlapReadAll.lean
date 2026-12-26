import Formal.ClockOverlapLocalCorner

/-! Two distinguished probabilities in the corner distribution
give the entire joint flag law. With exact marginals the inference
does not amplify the maximum absolute error in those two inputs. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

def outward (k : Fin n) (K : Table (Legal n)) := event (corner k) K (true,false,true)
def inward (k : Fin n) (K : Table (Legal n)) := event (corner k) K (false,true,false)

theorem out_read (h : 2 ≤ n) (t : OnCycle shift K) (k : Fin n) (z : Bool) :
    event (corner k) K (true,!z,z) = K (coords (z,k)) (shift (coords (z,k))) := by
  apply read_entry t (Or.inl rfl)
  intro i j b
  rw [sees h z _ _ k b]
  exact and_congr_right fun e => by rw [e]

theorem in_read (h : 2 ≤ n) (t : OnCycle shift K) (k : Fin n) (z : Bool) :
    event (corner k) K (false,z,!z) = K (shift (coords (z,k))) (coords (z,k)) := by
  apply read_entry t (Or.inr (shift.symm_apply_apply _).symm)
  intro i j b
  have r : i = shift j ∨ i = shift.symm j := by
    rcases b with rfl|rfl <;> simp
  rw [exchanged h z _ _ k b,sees h z _ _ k r,and_comm]
  exact and_congr_left fun e => by rw [e]

/-- With one such frequency table at each site no input marginals are needed. -/
theorem all_sites (h : 2 ≤ n) (t : OnCycle shift K) (s : OnCycle shift B)
    (u : ∀ k, event (corner k) K = event (corner k) B) : K = B := by
  have z (a : Legal n) : K a (shift a) = B a (shift a) ∧ K (shift a) a = B (shift a) a := by
    obtain ⟨⟨b,k⟩,rfl⟩ := coords.surjective a
    rw [← out_read h t,← out_read h s,← in_read h t,← in_read h s,u]
    exact ⟨rfl,rfl⟩
  funext i j
  by_cases a : j = shift i
  · exact a.symm ▸ (z i).1
  by_cases b : j = shift.symm i
  · simpa only [b,Equiv.apply_symm_apply] using (z (shift.symm i)).2
  rw [t i j a b,s i j a b]

theorem left_count (h : 2 ≤ n) (t : OnCycle shift K) (k : Fin n) :
    outward k K = K (coords (true,k)) (shift (coords (true,k))) := out_read h t k true

theorem right_count (h : 2 ≤ n) (t : OnCycle shift K) (k : Fin n) :
    inward k K = K (shift (coords (true,k))) (coords (true,k)) := in_read h t k true

theorem recover_table (h : 2 ≤ n) (s : Same shift B K) (k : Fin n)
    (f : outward k K = outward k B) (g : inward k K = inward k B) : K = B := by
  rw [left_count h s.right,left_count h s.left] at f
  rw [right_count h s.right,right_count h s.left] at g
  exact determine (separate h) s (Book.single h) _ f g

theorem no_amplification (h : 2 ≤ n) (s : Same shift B K) (k : Fin n) {ε : ℝ}
    (f : |outward k K - outward k B| ≤ ε) (g : |inward k K - inward k B| ≤ ε)
    (i j : Legal n) : |K i j - B i j| ≤ ε := by
  rw [left_count h s.right,left_count h s.left] at f
  rw [right_count h s.right,right_count h s.left] at g
  have u : |delta shift B K i| ≤ ε := by
    rcases one_bond (separate h) s (Book.single h) (coords (true,k)) i with r|r
    · exact r.symm ▸ f
    · rw [r,abs_neg]; exact g
  by_cases a : j = shift i
  · subst j; exact u
  by_cases b : j = shift.symm i
  · subst j
    rw [opposite (separate h) s,abs_neg]
    exact u
  rw [s.left i j a b,s.right i j a b,sub_zero,abs_zero]
  exact (abs_nonneg _).trans f

/-- If all unordered pairs are available, just one outcome suffices. -/
theorem one_read (h : 2 ≤ n) {seen : Legal n → Legal n → Prop}
    (s : Fits B seen K) (t : OnCycle shift B) (k : Fin n)
    (f : outward k K = outward k B) : K = B := by
  have r : OnCycle shift K := by
    intro i j a b
    have u := s.pairs i j
    have v : B j i = 0 := reverse t i j a b
    rw [t _ _ a b,v] at u
    linarith [s.pos i j,s.pos j i]
  apply recover_table h ⟨t,r,s.same,second s⟩ k f
  rw [left_count h r,left_count h t] at f
  rw [right_count h r,right_count h t]
  exact add_left_cancel ((congrArg (· + _) f.symm).trans (s.pairs _ _))

end ClockNetwork.Overlap.Network
