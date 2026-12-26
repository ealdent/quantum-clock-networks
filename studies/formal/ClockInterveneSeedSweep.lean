import Formal.ClockInterveneSeedTests

/-! Equal internal settings probe the total energy on the turned side. Even with arbitrary dimensions, time steps and fixed detectors, a stationary mixture with k terms has at most k frequencies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype O]

def used (H : A → ℝ) (S : Table (A × B)) : Finset ℝ :=
  (univ.filter (fun p : (A × B) × A × B => S p.1 p.2 ≠ 0)).image
    (fun p => jump H p.1 p.2)

theorem present (H : A → ℝ) (S : Table (A × B)) {x y} (h : S x y ≠ 0) :
    jump H x y ∈ used H S :=
  mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem few {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k : ℕ}
    (h : Invariant (sumLaw H F) S) (c : costAtMost S k) :
    Fintype.card ↥(used H S) ≤ k := by
  have v (a : ↥(used H S)) : ∃ x y, S x y ≠ 0 ∧ jump H x y = a.val := by
    obtain ⟨⟨x,y⟩,g,e⟩ := mem_image.mp a.property
    exact ⟨x,y,(mem_filter.mp g).2,e⟩
  choose x y z r using v
  exact bound h c x y (fun i j g => Subtype.ext ((r i).symm.trans (g.trans (r j)))) z

theorem measured {S : Table A} (s : State S) (T : Detector A O) (o : O) :
    (T.output S o : ℂ) = weight S (T.E o) := by
  apply conj_eq_iff_re.mp
  simp only [weight,map_sum,map_mul,← entry_symm s.gram,← entry_symm (T.pos o)]
  rw [sum_comm]

def sweep (H : A → ℝ) (t : ℝ) (S : Table (A × B)) (T : Detector (A × B) O) (o : O)
    (n : ℕ) : ℝ := T.output (turn (fun x => H x.1) S (n*t)) o

theorem expanded (H : A → ℝ) (t : ℝ) {S : Table (A × B)} (s : State S)
    (T : Detector (A × B) O) (o : O) (n : ℕ) :
    (sweep H t S T o n:ℂ) = ∑ x, ∑ y, (Pulse.wave (t * jump H x y))^n *
      (S x y * T.E o y x) := by
  rw [sweep,measured (turning s _ _)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [turn,Pulse.kick,ratio,← raised,jump]
  rw [show n*t*H x.1 - n*t*H y.1 = (n:ℝ)*(t*(H x.1-H y.1)) by ring,mul_assoc]

theorem sampled {l : ℕ} (H K : A → ℝ) (t : ℝ) (S : Table (A × B))
    (T : Detector (A × B) O) (o : O) (i : Fin l) :
    T.output (drive (fun x => H x.1) (fun x => K x.1) t (i,i) S) o =
      sweep (H+K) t S T o i.val := by
  have a : Pulse.wave ∘ phase (fun x : A × B => H x.1) (fun x => K x.1) t (i,i) =
      fun x => Pulse.wave (i.val * t * (H+K) x.1) := by
    funext x
    simp only [Function.comp_apply,phase,Pi.add_apply]
    congr 1
    ring
  rw [drive,a]
  rfl
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
