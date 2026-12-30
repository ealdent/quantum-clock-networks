import LatticeTTGauge
import HJSupport

/-! # Counting the two real quadratures on each unoriented ray of the torus lattice -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

def Forward (p : Lattice) : Prop :=
  0 < p 0 ∨ (p 0 = 0 ∧ 0 < p 1) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ 0 < p 2)

abbrev Ray := {p : Lattice // Forward p}

theorem forward_ne {p : Lattice} (hp : Forward p) : p ≠ 0 := by
  rintro rfl
  simp [Forward] at hp

theorem forward_iff {p : Lattice} (hp : p ≠ 0) : Forward p ↔ ¬Forward (-p) := by
  have h : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
    by_contra! e
    apply hp
    funext i
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  simp only [Forward,Pi.neg_apply]
  omega

theorem no_reverse (p q : Ray) : p.val ≠ -q.val := by
  intro he
  have h := p.property
  rw [he] at h
  exact (forward_iff (forward_ne q.property)).mp q.property h

theorem freq_ge_one {p : Lattice} (hp : p ≠ 0) : 1 ≤ freq p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  have e : 1 ≤ (p i)^2 := by have u := sq_pos_of_ne_zero hi; omega
  have t : (1:ℝ) ≤ (p i:ℝ)^2 := by exact_mod_cast e
  apply Real.one_le_sqrt.mpr
  exact t.trans (Finset.single_le_sum (f := fun j => (p j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

abbrev Index := Ray × Fin 2 × Fin 2

def K (i : Index) := freq i.1.val

def shift (q : Fin 2) := if q = 0 then (0:ℝ) else Real.pi/2

theorem K_ge_one (i : Index) : 1 ≤ K i := freq_ge_one (forward_ne i.1.property)
theorem K_pos (i : Index) : 0 < K i := zero_lt_one.trans_le (K_ge_one i)

#print axioms forward_iff
#print axioms no_reverse
#print axioms K_ge_one

end ADM.Quantum.TensorForm
