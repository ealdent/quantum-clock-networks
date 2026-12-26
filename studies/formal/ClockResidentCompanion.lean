import Formal.ClockResidentFixed
import Formal.ClockResidentWitness

/-! Compare two actual local stationary laws, the original notebook
and the complete neighbouring receipt. Their current diagonal data
coincide. The same local readout separates them. It does not separate
two accounts of the origin of the receipt. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset StillGround
variable {n : ℕ}

def paper (e : Mask n ≃ Mask n) (r : Cube (Trace.Wire n)) (z : Point n) :=
  Trace.frozen e 1 (z,r)

def flags (r : Cube (Trace.Wire n)) (j : Fin n) := r (j,false,false)

theorem move_one (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e)
    (a : Mask n) (ha : Good a) : Cell.One a (e a) := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  obtain ⟨x,y⟩ := on_fault h a k hk
  rcases he with rfl|rfl
  · exact ⟨k,by rw [x,link,if_pos ((gate_iff h hk k).mpr (Or.inl rfl))]⟩
  · exact ⟨back k,by rw [y,link,if_pos ((gate_iff h hk (back k)).mpr (Or.inr rfl))]⟩

theorem same_data (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e) (z : Point n) :
    ∑ r, Complex.normSq (paper e r z) = Complex.normSq (ray plain 1 z) := by
  simp [paper,Trace.imitate h e he,Law.recorded,apply_ite Complex.normSq]

variable [NeZero n] (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e)
include h he

theorem possible : 0 < mass (paper e) := by
  unfold mass Law.mass
  rw [sum_comm]
  simp only [same_data h e he]
  change 0 < Law.mass (ray (plain (n := n)) 1)
  rw [ground_mass]
  have t : (0:ℝ) < Fintype.card (Data n) := by exact_mod_cast Fintype.card_pos
  have u : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  positivity

theorem adjacent : neighbours (paper e) flags = mass (paper e) := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
  by_cases k : paper e r z = 0
  · simp [k]
  · apply if_pos
    unfold paper at k
    rw [Trace.imitate h e he,Law.recorded] at k
    have q : Trace.prior e z = r := by by_contra d; exact k (if_neg d)
    rw [if_pos q] at k
    have ok : Good z.1 := ((valid plain z.1 z.2.1 z.2.2).mp
      (by by_contra d; exact k (on_support _ _ z d))).1
    rw [← q]
    exact move_one h e he _ ok

/-- Same statistic and current data as the observer-only comparison.
The additional physical notebook can be read, but need not be. -/
theorem comparison (i : Fin n) :
    ((law plain h).withLog (Trace.prior e)).energy (Trace.frozen e 1) = 0 ∧
    plus (Axes.fixed i) (paper e) / mass (paper e) = 1/2 ∧
    single i = 1/2 + q/n := by
  exact ⟨(Trace.full_imitation h e he _).mpr ⟨1,rfl⟩,
    one_site _ _ _ (adjacent h e he) (possible h e he),prediction h i⟩

end ClockNetwork.Resident.Ring.Parity
