import Formal.ClockInterveneMenuNearest

/-! Read the effect of deleting a set of coherences directly from a pair of agreement rates. A button and its reverse detect orthogonal quadratures. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable {H : A → ℝ} {K : B → ℝ}

def flip (p : Panel H K) : Panel H K :=
  (opposite H p.1,opposite K p.2)

def pairContrast (a b : Prop) (u v : ℝ) : ℝ :=
  if a then (if b then 0 else (u+v-1)/2)
  else (if b then (u-v)/2 else u-1/2)

/-- At most two entries. This is the residual removed by dephasing Q. -/
def residual (Q : A × B → ℝ) (f : Panel H K → ℝ) (p : Panel H K) :=
  pairContrast (Q (p.1.val.1,p.2.val.1) = Q (p.1.val.2,p.2.val.2))
    (Q (p.1.val.1,p.2.val.2) = Q (p.1.val.2,p.2.val.1)) (f p) (f (flip p))

variable [Fintype A] [Fintype B] {R : Table (A × B)}

theorem both_phases (r : State R) (i j : A) (k l : B) :
    agree R (probe i j phase) (probe k l phase) =
    1/2 + (R (i,k) (j,l)).im + (R (i,l) (j,k)).re := by
  rw [main_pair r,mul_assoc,mul_assoc (R (i,l) (j,k)),← map_mul,phase_sq,conj_I]
  have t : conj phase * phase = 1 := by
    rw [mul_comm,mul_conj,normSq_eq_norm_sq,phase_unit]
    simp
  simp [t,mul_re]

theorem two_phases (r : State R) (i j : A) (k l : B) :
    agree R (probe j i phase) (probe l k phase) =
    1/2 - (R (i,k) (j,l)).im + (R (i,l) (j,k)).re := by
  rw [both_phases r,entry_symm r.gram (j,l) (i,k),entry_symm r.gram (j,k) (i,l),
    conj_im,conj_re,sub_eq_add_neg]

theorem exactly (Q : A × B → ℝ) (r : State R) (p : Panel H K) :
    residual Q (table H K R) p = table H K R p - table H K (cut Q R) p := by
  obtain ⟨⟨⟨i,j⟩,g⟩,⟨⟨k,l⟩,h⟩⟩ := p
  simp only [residual,pairContrast,table,rate,flip,opposite,Equiv.coe_fn_mk,Prod.swap_prod_mk,ask]
  have s := cut_state Q r
  by_cases a : i = j
  · subst j
    by_cases b : k = l
    · subst l
      simp only [if_true,chance r,chance s,expand,spot_sum,cut,sub_self]
    simp only [b,Ne.symm b,if_false,if_true,first_conditional r,first_conditional s]
    by_cases e : Q (i,k) = Q (i,l)
    · simp [e,cut]
    simp [e,Ne.symm e,cut]
  by_cases b : k = l
  · subst l
    simp only [a,Ne.symm a,if_false,if_true,second_conditional r,second_conditional s]
    by_cases e : Q (i,k) = Q (j,k)
    · simp [e,cut]
    simp [e,cut]
  simp only [a,b,Ne.symm a,Ne.symm b,if_false]
  rw [two_phases r i j k l,both_phases r,both_phases s]
  by_cases e : Q (i,k) = Q (j,l) <;> by_cases f : Q (i,l) = Q (j,k) <;>
    simp [cut,e,f]
  ring

theorem constant_on (Q : A × B → ℝ) (r : State R) (u : Invariant Q R) (p : Panel H K) :
    residual Q (table H K R) p = 0 := by
  rw [exactly Q r,cut_eq u,sub_self]

end Menu

end ClockNetwork.Intervene.Visibility
