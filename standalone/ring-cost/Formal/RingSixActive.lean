import Formal.RingSixSpikes
import Formal.RingSixMinor

/-!
The three isolated sites around the assisting triangle contribute
arbitrary two-by-two tables of nonzero scalars on a bright row.
If such a table is invertible, each adjacent family has four
independent matrices. This conclusion uses all four local labels.
-/
noncomputable section
namespace RingSix

abbrev Quad (k : Type*) := H → M k

def equalEnds (x y z : H) := ∃ i : D, x = hh i ∧ y = hh i ∧ z = hh i

def sides (P Q R : M ℂ) (x y z : H) :=
  P x.2 y.1 * Q y.2 z.1 * R z.2 x.1

structure Active (A B C : Quad ℂ) (P Q R : M ℂ) : Prop where
  p : Full P
  q : Full Q
  r : Full R
  back : ∀ i j k, ¬equalEnds i j k → tri (A i) (B j) (C k) = sides P Q R i j k
  changed : ∀ i, tri (A (hh i)) (B (hh i)) (C (hh i)) ≠ sides P Q R (hh i) (hh i) (hh i)

variable {A B C : Quad ℂ} {P Q R : M ℂ}

theorem test_quad {a : H → ℂ} (z : ∑ i, a i • A i = 0) (X Y : M ℂ) :
    ∑ i, a i*tri (A i) X Y = 0 := by
  have q := congrArg (fun U => pair U (mm X Y)) z
  simp only [pair_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul,add_zero,
    Finset.sum_mul] at q
  simpa only [tri_pair,pair_eq,mul_add,← mul_assoc,Finset.sum_add_distrib] using q

theorem ends_ne (x y z : H) (p : y.2 ≠ z.1) : ¬equalEnds x y z := by
  rintro ⟨i,_,rfl,rfl⟩
  exact p rfl

theorem no_mix (x : H) (i : D) (n : x ≠ hh i) : ¬equalEnds x (hh i) (hh i) := by
  rintro ⟨j,f,g,_⟩
  exact n (f.trans g.symm)

theorem eliminate_pair (p : Full P) (d : det P ≠ 0) {a b : ℂ}
    (h : ∀ j, a*P 0 j + b*P 1 j = 0) : a = 0 ∧ b = 0 := by
  have x : a*det P = 0 := by
    simp only [det,wedge]
    linear_combination P 1 1*h 0 - P 1 0*h 1
  have u := (mul_eq_zero.mp x).resolve_right d
  refine ⟨u,?_⟩
  have k := h 0
  rw [u,zero_mul,zero_add] at k
  exact (mul_eq_zero.mp k).resolve_right (p _ _)

namespace Active
variable (f : Active A B C P Q R)
include f

theorem rot : Active B C A Q R P := by
  refine ⟨f.q,f.r,f.p,?_,?_⟩
  · intro i j k n
    rw [← cycle,f.back]
    · simp only [sides]; ring
    · rintro ⟨t,x,y,z⟩
      exact n ⟨t,y,z,x⟩
  intro i n
  apply f.changed i
  rw [cycle,n]
  simp only [sides]; ring

theorem base {a : H → ℂ} (z : ∑ i, a i • A i = 0) (j k : D) :
    ∑ i : H, a i * (P i.2 j * R k i.1) = 0 := by
  have e := test_quad z (B (j,0)) (C (1,k))
  apply mul_right_cancel₀ (f.q 0 1)
  rw [zero_mul,Finset.sum_mul,← e]
  apply Finset.sum_congr rfl
  intro i _
  rw [f.back _ _ _ (ends_ne _ _ _ (by exact (show (0:D) ≠ 1 by decide))),sides]
  ring

theorem isolate {a : H → ℂ} (z : ∑ i, a i • A i = 0) (t : D) : a (hh t) = 0 := by
  have g : ∑ i, a i * sides P Q R i (hh t) (hh t) = 0 := by
    convert congrArg (fun u => u * Q t t) (f.base z t t) using 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [sides,hh]; ring
    · exact (zero_mul _).symm
  let x := hh t
  have d := test_quad z (B x) (C x)
  have eq : ∑ i, a i * (tri (A i) (B x) (C x) - sides P Q R i x x) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,d,g,sub_self]
  rw [Finset.sum_eq_single x] at eq
  · exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (f.changed t))
  · intro i _ n
    rw [f.back _ _ _ (no_mix _ _ n),sub_self,mul_zero]
  · simp

theorem independent (d : det P ≠ 0 ∨ det R ≠ 0) : LinearIndependent ℂ A := by
  apply Fintype.linearIndependent_iff.mpr
  intro a z
  have l : a (0,0) = 0 := f.isolate z 0
  have r : a (1,1) = 0 := f.isolate z 1
  have h := f.base z
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,l,r,zero_mul,zero_add,add_zero] at h
  have mid : a (0,1) = 0 ∧ a (1,0) = 0 := by
    rcases d with p|q
    · obtain ⟨x,y⟩ := eliminate_pair f.p p (a := a (1,0)*R 0 1) (b := a (0,1)*R 0 0)
        (fun j => by rw [← h j 0]; ring)
      exact ⟨(mul_eq_zero.mp y).resolve_right (f.r _ _),(mul_eq_zero.mp x).resolve_right (f.r _ _)⟩
    · have k : det (trn R) ≠ 0 := by rw [det_trn]; exact q
      obtain ⟨x,y⟩ := eliminate_pair (P := trn R) (fun i j => f.r j i) k
        (a := a (0,1)*P 1 0) (b := a (1,0)*P 0 0)
        (fun j => by rw [← h 0 j]; simp only [trn]; ring)
      exact ⟨(mul_eq_zero.mp x).resolve_right (f.p _ _),(mul_eq_zero.mp y).resolve_right (f.p _ _)⟩
  rintro ⟨i,j⟩
  rcases casesD i with rfl|rfl <;> rcases casesD j with rfl|rfl
  · exact l
  · exact mid.1
  · exact mid.2
  · exact r

end Active
end RingSix
