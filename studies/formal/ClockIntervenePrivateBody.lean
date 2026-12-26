import Formal.ClockIntervenePrivateSource

/-! Command correlations invisible after losing any one device component. On the support of the stationary input, every off-diagonal entry changes all four physical labels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Correlation
open Pattern
variable {l : ℕ}
def base (m : ℕ) : Table (Device m) :=
  fun x y => if x = y then freshSource (Fin m) x y else 0

/-- Agreement in at least one clock or one meter label. -/
def coincide (x y : Device m) :=
  x.1.1 = y.1.1 ∨ x.1.2 = y.1.2 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2

theorem rigid {x y : Device m} (s : L x = L y) (a : repeated x) (b : repeated y)
    (c : coincide x y) : x = y := by
  have u : H x = H y := by linarith [(neutral a).2,(neutral b).2]
  have f : x.1.1 = y.1.1 ∨ x.2.1 = y.2.1 := by
    simpa only [coincide,← a.1,← a.2,← b.1,← b.2,or_self,← or_assoc] using c
  have e : x.1.1 = y.1.1 ∧ x.2.1 = y.2.1 := by
    simp only [H,P] at u
    rcases f with f|f
    · rw [f] at u
      exact ⟨f,Fin.ext (by exact_mod_cast (sub_right_inj.mp u))⟩
    rw [f] at u
    exact ⟨Fin.ext (by exact_mod_cast (sub_left_inj.mp u)),f⟩
  exact Prod.ext (Prod.ext e.1 (a.1.symm.trans (e.1.trans b.1)))
    (Prod.ext e.2 (a.2.symm.trans (e.2.trans b.2)))

theorem same_entry (q : Question l) {x y : Device m} (c : coincide x y) :
    setup m q x y = base m x y := by
  by_cases g : x = y
  · subst y
    simp only [setup,cut,reading,drive,Pulse.kick,Function.comp_apply,
      Pulse.wave_unit,one_mul,base,if_true]
  rw [base,if_neg g]
  by_contra h
  obtain ⟨r,a,b⟩ := supported q h
  exact g (rigid r a b c)

def conditioned (m l : ℕ) := scheduled (setup m (l := l))
def separateInput (m l : ℕ) := scheduled (fun _ : Question l => base m)

theorem missing_device (q w : Question l) {x y : Device m} (h : coincide x y) :
    conditioned m l (q,x) (w,y) = separateInput m l (q,x) (w,y) := by
  simp only [conditioned,separateInput,scheduled,same_entry _ h]

theorem independent_input (m l : ℕ) : Fresh (separateInput m l) (base m) :=
  fun q x y => entry _ q x y

theorem actual [NeZero m] [NeZero l] :
    State (conditioned m l) ∧
    Invariant (ignoreLabel (fun x => H x + K x)) (conditioned m l) ∧
    left (conditioned m l) = commands l true true := by
  refine ⟨valid (fun q => prepared_each q),?_,uniform_labels (fun q => prepared_each q)⟩
  have a : (fun x : Device m => H x + K x) = L := (funext additive).symm
  rw [a]
  exact stationary (fun _ => Sector.fixed _ _)

theorem dependent [NeZero m] (e : 2 ≤ m) (l : ℕ) (h : m ≤ l) :
    ¬ ∃ ρ, Fresh (conditioned m l) ρ := by
  haveI : NeZero l := ⟨by omega⟩
  rintro ⟨ρ,f⟩
  let i : Fin l := ⟨1,by omega⟩
  have c : block (applyGate H K (Pattern.tick m) (conditioned m l)) (i,i) =
      block (applyGate H K (Pattern.tick m) (conditioned m l)) (0,0) :=
    indistinguishable _ _ _ f actual.2.1 (same_difference.mpr (by simp))
  have g : trial (Pattern.response m) H K (Pattern.tick m) (conditioned m l) ((i,i),true,true)
      = trial (Pattern.response m) H K (Pattern.tick m) (conditioned m l) ((0,0),true,true) := by
    rw [trial,reads,reads,c]
  unfold conditioned at g
  rw [copies_all l true true,transcript,included,included,on_diagonal,
    if_neg (show ¬ m ∣ i.val from fun v => (Nat.not_le.mpr e)
      (Nat.le_of_dvd (show 0 < i.val from Nat.zero_lt_one) v)),mul_zero] at g
  exact (mul_pos portion_pos (initial (m := m) (l := l))).ne g
end Correlation
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
