import Frontiers.path_capacity.extensions.SharpSpacing

/-! Only two distinct occupied energies fit on a line with a common pairwise distance. The speed fixes their total populations, allowing arbitrary degeneracies. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {x L : ℝ}

def spectrum (C : Clock d) (L x : ℝ) : Prop :=
  ∃ a b : C.active, univ = ({a,b} : Finset C.active) ∧ a.val-b.val = 2*x ∧
    C.mass a + C.mass b = 1 ∧ C.mass a * C.mass b = (L/(2*x))^2

theorem spacing (k : fixedGap C x) (h : 0 < x) {a b : C.active} (n : a ≠ b) :
    a.val - b.val = 2*x ∨ b.val - a.val = 2*x := by
  obtain ⟨i,l,p⟩ := C.represents b
  obtain ⟨j,r,t⟩ := C.represents a
  have u := k i j p t (by rw [l,r];exact fun e => n (Subtype.ext e.symm))
  rw [l,r,abs_eq h.le] at u
  exact u.imp (by intro;linarith) (by intro;linarith)

theorem cover (k : fixedGap C x) (h : 0 < x) {a b : C.active} (g : a.val-b.val = 2*x) :
    (univ : Finset C.active) = {a,b} := by
  ext e
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  by_contra! n
  rcases spacing k h n.1 with p|p <;> rcases spacing k h n.2 with r|r <;> linarith

theorem shape (l : 0 < L) (h : 0 < x) (b : C.spread = L) (k : fixedGap C x) :
    spectrum C L x := by
  have make (a b' : C.active) (u : a.val-b'.val = 2*x) : spectrum C L x := by
    have y := cover k h u
    have z := C.two_sums y (show a ≠ b' by intro n;rw [n] at u;linarith)
    refine ⟨a,b',y,u,z.1,?_⟩
    have m := z.2.1
    rw [b,u] at m
    rw [div_pow,eq_div_iff (by positivity)]
    exact m.symm
  obtain ⟨i,j,p,r,n⟩ := two (l.trans_eq b.symm)
  let a : C.active := ⟨C.energy i,C.occupied p⟩
  let c : C.active := ⟨C.energy j,C.occupied r⟩
  exact (spacing k h (a:=a) (b:=c) (fun e => n (congrArg Subtype.val e))).elim
    (make a c) (make c a)

theorem opposite {a b : Interval} (e : |b.val-a.val| = 1) :
    (a = start ∧ b = finish) ∨ (a = finish ∧ b = start) := by
  rcases (abs_eq zero_le_one).mp e with t|t
  · left
    exact ⟨Subtype.ext (show a.val = 0 by linarith [a.property.1,b.property.2]),
      Subtype.ext (show b.val = 1 by linarith [a.property.1,b.property.2])⟩
  right
  exact ⟨Subtype.ext (show a.val = 1 by linarith [a.property.2,b.property.1]),
    Subtype.ext (show b.val = 0 by linarith [a.property.2,b.property.1])⟩

end
end ChosenDate
