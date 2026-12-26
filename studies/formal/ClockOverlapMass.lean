import Formal.ClockOverlapShortProbe

/-! No postselection on the visible flags. Their law includes every
physical term on the permitted support, hence all of the Born mass. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Pair (Row)
open RingPair (Admitted instrument)

def Supported (f : Row n → ℂ) := ∀ r, ¬Admitted r → f r = 0

theorem total (h : 2 ≤ n) {f : Row n → ℂ} (s : Supported f) :
    ∑ i, row (flags f) i = Law.mass f := by
  simp only [row,flags,Law.mass]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases p : Admitted r
  · let a : Legal n := ⟨r.1.flags,p.1⟩
    let b : Legal n := ⟨r.2.flags,(RingPair.other h p).1.1⟩
    rw [sum_eq_single a]
    · rw [sum_eq_single b,if_pos ⟨rfl,rfl⟩]
      · exact fun j _ t => if_neg fun z => t (Subtype.ext z.2.symm)
      · simp
    · exact fun i _ t => sum_eq_zero fun _ _ => if_neg fun z => t (Subtype.ext z.1.symm)
    · simp
  · simp [s r p]

theorem all_ground (h : 2 ≤ n) {f g : Row n → ℂ}
    (u : (instrument n).energy f = 0) (v : (instrument n).energy g = 0)
    (a : Law.mass f = Law.mass g) (k : Fin n)
    (b : prob k (flags f) = prob k (flags g)) :
    flags f = flags g := by
  apply short h (ground h u) (ground h v) k _ b
  rw [total h ((RingPair.all_ground h f).mp u).1,total h ((RingPair.all_ground h g).mp v).1,a]

omit [NeZero n] in
/-- Seeing a diagonal discrepancy forces the reverse alignment on
that reading, under just the hard checks. -/
theorem excludes (h : 2 ≤ n) (x : Wire.Word n) {a b : Legal n}
    (e : Admitted (words x a b)) (k : Fin n) (d : mismatch k a b) :
    b = shift.symm a :=
  ((physical h x a b).mp e).resolve_left (fun t => d (by rw [t]; rfl))

end ClockNetwork.Overlap.Network
