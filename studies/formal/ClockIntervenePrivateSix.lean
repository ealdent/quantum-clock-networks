import Formal.ClockIntervenePrivateAverage

/-! Every reduction obtained by discarding one of the six physical factors is identical to a genuinely independent reference. Only the joint input is correlated. -/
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
abbrev Whole (m : ℕ) := Question (2*m) × Device m

/-- Matrix elements of the six partial traces. The first two drop
one choice and the remaining four drop one device component. -/
def agreesOnFive (r s : Table (Whole m)) :=
  (∀ b c x y, ∑ a, r ((a,b),x) ((a,c),y) = ∑ a, s ((a,b),x) ((a,c),y)) ∧
  (∀ b c x y, ∑ a, r ((b,a),x) ((c,a),y) = ∑ a, s ((b,a),x) ((c,a),y)) ∧
  ∀ (q w : Question (2*m)) (i j k u v z : Fin m),
    (∑ a, r (q,(a,i),j,k) (w,(a,u),v,z) = ∑ a, s (q,(a,i),j,k) (w,(a,u),v,z)) ∧
    (∑ a, r (q,(i,a),j,k) (w,(u,a),v,z) = ∑ a, s (q,(i,a),j,k) (w,(u,a),v,z)) ∧
    (∑ a, r (q,(i,j),a,k) (w,(u,v),a,z) = ∑ a, s (q,(i,j),a,k) (w,(u,v),a,z)) ∧
    (∑ a, r (q,(i,j),k,a) (w,(u,v),z,a) = ∑ a, s (q,(i,j),k,a) (w,(u,v),z,a))

theorem marginals [NeZero m] :
    agreesOnFive (conditioned m (2*m)) (separateInput m (2*m)) := by
  refine ⟨missing_first,missing_second,?_⟩
  intro q w i j k u v z
  refine ⟨?_,?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro a _ <;>
    apply missing_device q w <;> simp [coincide]

theorem genuine (m l : ℕ) :
    separateInput m l = prepare l true true (base m) := by
  funext ⟨q,x⟩ ⟨w,y⟩
  by_cases h : q = w
  · subst w
    exact ((independent_input m l) q x y).trans ((fresh _ _ _ _) q x y).symm
  have z : ¬(q.1 = w.1 ∧ q.2 = w.2) := fun t => h (Prod.ext t.1 t.2)
  simp only [separateInput,scheduled,if_neg h,prepare,commands,tensor,withProgram,coin,if_true,cut]
  by_cases a : q.1 = w.1
  · have b : q.2 ≠ w.2 := fun k => z ⟨a,k⟩
    simp [Fin.ext_iff.mpr.mt b]
  simp [Fin.ext_iff.mpr.mt a]

theorem nonproduct [NeZero m] (h : 2 ≤ m) :
    ¬ Independent (conditioned m (2*m)) := by
  intro s
  unfold Independent PairTest.separate at s
  rw [actual.2.2,same_source] at s
  refine dependent h (2*m) (by omega) ⟨base m,?_⟩
  rw [← s]
  exact fresh _ _ _ _

theorem remains (m : ℕ) (l : ℕ) (t : ℝ) :
    applyGate H K t (conditioned m l) = conditioned m l := by
  funext ⟨q,x⟩ ⟨w,y⟩
  by_cases a : q = w
  · subst w
    change block (applyGate H K t (conditioned m l)) q x y = _
    rw [branch,driven,conditioned,entry,mul_left_comm]
    rw [← driven H K t q,untouched]
    exact (entry _ _ _ _).symm
  simp [applyGate,Pulse.kick,conditioned,scheduled,a]

/-- A single stationary explanation. The source marginal has no
off-diagonal entries, and no fresh controlled preparation can do this. -/
theorem six (m : ℕ) [NeZero m] (h : 2 ≤ m) :
    ∃ R : Table (Whole m), State R ∧
      Invariant (ignoreLabel (fun x => H x + K x)) R ∧
      left R = commands (2*m) true true ∧ right R = base m ∧
      agreesOnFive R (prepare (2*m) true true (base m)) ∧ ¬ Independent R ∧
      (∀ t, applyGate H K t R = R) ∧
      ∀ (a b : Bool), trial (Pattern.response m) H K (Pattern.tick m) R =
        record m (2*m) a b := by
  refine ⟨conditioned m (2*m),actual.1,actual.2.1,actual.2.2,same_source,?_,
    nonproduct h,remains _ _,fun _ _ => copies_all _ _ _⟩
  rw [← genuine]
  exact marginals

end Correlation
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
