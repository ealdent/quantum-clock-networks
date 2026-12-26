import Formal.ClockInterveneFit

/-! A uniformly unknown phase shared across preparations survives
crossed-meter controls. A marginal check of each box misses the link. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev doubleLaw := sumLaw whole whole

theorem crossed_cut (ρ : Table (Box × Box)) :
    cross (cut doubleLaw ρ) = cut whole (cross ρ) := by
  funext i j
  have g (x y : Pair) : doubleLaw ((i.1,x),(y,i.2)) = doubleLaw ((j.1,x),(y,j.2))
      ↔ whole i = whole j := by
    unfold doubleLaw whole sumLaw
    constructor <;> intro h <;> linarith
  simp only [cross,cut,g]
  split <;> simp

def shared := cut doubleLaw (tensor target target)

theorem shared_preparation :
    State shared ∧ Invariant doubleLaw shared ∧
    left shared = shadow ∧ right shared = shadow ∧ cross shared = shadow := by
  refine ⟨cut_state _ (tensor_state target_optimal.1 target_optimal.1),fixed _ _,?_⟩
  obtain ⟨a,b⟩ := marginals target_optimal.1 target_optimal.1
  rw [shared,doubleLaw,cut_left,cut_right,a,b,
    show cross (cut (sumLaw whole whole) (tensor target target)) = _ from
      crossed_cut (tensor target target),cross_same,
    show separate target = target from target_optimal.2.1]
  exact ⟨rfl,rfl,rfl⟩

theorem shared_wins (a b r s : Bool) :
    count (left shared) a b r s = count target a b r s ∧
    count (cross shared) a b r s = count target a b r s := by
  rw [shared_preparation.2.2.1,shared_preparation.2.2.2.2,shadow,same_counts]
  exact ⟨rfl,rfl⟩

theorem actually_shared : ¬ Independent shared := by
  intro h
  have m : shared = tensor shadow shadow := by
    conv_lhs => rw [← show separate shared = shared from h]
    rw [separate,shared_preparation.2.2.1,shared_preparation.2.2.2.1]
  have k := shared_preparation.2.2.2.2
  rw [m,cross_same] at k
  exact shadow_model.2.2.2.2 k

/-- For any independent target preparation, pinching at the level of
the whole bank of clocks preserves *every* energy-stable final test on
the bank. It need not preserve independence in the alternative. -/
theorem whole_bank {X : Type} [Fintype X] (H : X → ℝ) (ρ : Table X) (s : State ρ) :
    ∃ σ : Table X, State σ ∧ Invariant H σ ∧
    ∀ F : Table X, Invariant H F → weight σ F = weight ρ F :=
  ⟨cut H ρ,cut_state _ s,fixed _ _,fun _ h => invariant_read h ρ⟩

end ClockNetwork.Intervene.PairTest
