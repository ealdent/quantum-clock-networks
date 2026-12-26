import Formal.ClockResidentFlow

/-! A distribution-free formulation of the obstruction for finite
weighted samples of comparisons. The hidden worlds and report alphabets
need not be finite. Each question asks only whether two worlds are
distinguishable at a particular port. -/
noncomputable section
namespace ClockNetwork.Resident.Learning
open Finset
variable {W X Y Ω : Type}

def Reads (f : W → X) (g : W → Y) := ∃ d : Y → X, ∀ u, d (g u) = f u

theorem distinctions [Nonempty X] (f : W → X) (g : W → Y) :
    Reads f g ↔ ∀ u v, g u = g v → f u = f v := by
  constructor
  · rintro ⟨d,h⟩ u v he
    rw [← h,← h v,he]
  · intro h
    classical
    let d (y : Y) := if e : ∃ u, g u = y then f e.choose else Classical.arbitrary X
    refine ⟨d,fun u => ?_⟩
    have e : ∃ v, g v = g u := ⟨u,rfl⟩
    rw [show d (g u) = f e.choose by simp only [d,dif_pos e]]
    exact h _ _ e.choose_spec

variable [Fintype Ω] (w : Ω → ℝ)
open scoped Classical in
def indistinguishable (f : Ω → W → X) (u v : W) : ℝ :=
  ∑ t, if f t u = f t v then w t else 0

open scoped Classical in
def newAt (f : Ω → W → X) (g : Ω → W → Y) (u v : W) : ℝ :=
  ∑ t, if f t u = f t v ∧ g t u ≠ g t v then w t else 0

theorem account (f : Ω → W → X) (g : Ω → W → Y) (u v : W) :
    newAt w f g u v - newAt w g f u v =
    indistinguishable w f u v - indistinguishable w g u v := by
  classical
  simp only [newAt,indistinguishable,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases x : f t u = f t v <;> by_cases y : g t u = g t v <;> simp [x,y]

/-- No probabilities over the hidden worlds and no information rank
are needed. The marginal premise concerns *availability of distinctions*
and is not a consequence of matching raw output histograms. -/
theorem no_gain [Nonempty X] [Nonempty Y] (f : Ω → W → X) (g : Ω → W → Y)
    (hw : ∀ t, 0 ≤ w t)
    (stationary : ∀ u v, indistinguishable w f u v = indistinguishable w g u v)
    (keep : ∀ t, Reads (f t) (g t)) :
    ∀ t, 0 < w t → Reads (g t) (f t) := by
  classical
  intro t ht
  apply (distinctions _ _).mpr
  intro u v e
  have loss : newAt w g f u v = 0 := by
    apply sum_eq_zero
    intro z _
    split
    · next h => exact (h.2 ((distinctions _ _).mp (keep z) u v h.1)).elim
    · rfl
  have z := account w f g u v
  rw [stationary u v,loss,sub_self,sub_zero,newAt,
      sum_eq_zero_iff_of_nonneg (fun i _ => by split; exact hw i; exact le_rfl)] at z
  by_contra h
  exact ht.ne' (by simpa [e,h] using z t (mem_univ _))

/-- One crucial difference between an operational record and a
presentation. Two projections of the same accessible word can behave
differently. A fixed readout cannot learn by looking at that same word. -/
theorem same_access (f g : W → X) (e : ∀ u, f u = g u) : Reads g f :=
  ⟨id,fun u => e u⟩

/-- A control. Pooling contexts can hide every gain. In context t the
first word is t, the second is t XOR the lamp. Raw counts agree even
for each fixed lamp, but separability of opposite lamps changes. -/
theorem totals_mislead :
    (∀ lamp : Bool, ∀ score : Bool → ℝ,
      (∑ t : Bool, score t) = ∑ t : Bool, score (t ^^ lamp)) ∧
    (∀ t : Bool, Reads (fun _ : Bool => t) (fun lamp : Bool => t ^^ lamp) ∧
      ¬ Reads (fun lamp : Bool => t ^^ lamp) (fun _ : Bool => t)) := by
  constructor
  · intro lamp score
    cases lamp <;> simp [add_comm]
  · intro t
    refine ⟨⟨fun _ => t,fun _ => rfl⟩,?_⟩
    rintro ⟨d,h⟩
    have g := (h false).symm.trans (h true)
    simp at g

end ClockNetwork.Resident.Learning
