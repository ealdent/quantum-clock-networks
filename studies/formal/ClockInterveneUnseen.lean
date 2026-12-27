import Formal.ClockInterveneDephase
import Formal.ClockInterveneCount

/-! Distinguishable phase labels of an inaccessible sector with arbitrary energy multiplicities. A single common operation on all systems may read out the answer. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {m : ℕ} {L O : Type}
variable (H K : A → ℝ) (E : B → ℝ) (t : ℝ)

def sameWave (label : B → L) :=
  ∀ i j, label i = label j → Pulse.wave (t*E i) = Pulse.wave (t*E j)

theorem raised (x : ℝ) (n : ℕ) : Pulse.wave (n*x) = (Pulse.wave x)^n := by
  induction n with
  | zero => simp [Pulse.wave]
  | succ n h => rw [Nat.cast_succ,add_mul,one_mul,Pulse.wave_add,h,pow_succ]

theorem resonance {label : B → L} (a : sameWave E t label)
    {i j : B} (e : label i = label j) (q w : Question m) :
    Pulse.wave (amount t q w * (E j - E i)) = 1 := by
  have h : Pulse.wave (t * (E j - E i)) = 1 := by
    rw [mul_sub,← ratio,a _ _ e,Pulse.wave_unit]
  rw [show amount t q w * (E j-E i) =
      (q.1.val:ℝ)*(t*(E j-E i)) - (w.1.val:ℝ)*(t*(E j-E i)) by unfold amount; ring,
    ← ratio,raised,raised,h]
  simp

/-- Dephasing across the phase classes makes the response depend only
on the setting difference. The whole initial state is stationary. -/
theorem after_seal {label : B → L} (a : sameWave E t label) {r : Table (A × B)}
    (s : Invariant (sumLaw (fun x => H x + K x) E) r)
    {q w : Question m} (d : difference q = difference w) :
    expose H K t (sealed label r) q = expose H K t (sealed label r) w := by
  change drive (H ∘ Prod.fst) (K ∘ Prod.fst) t q (sealed label r) =
      drive (H ∘ Prod.fst) (K ∘ Prod.fst) t w (sealed label r)
  funext i j
  by_cases b : sumLaw (fun x => H x + K x) E i = sumLaw (fun x => H x + K x) E j
  · by_cases e : label i.2 = label j.2
    · rw [multiplier _ _ t d]
      simp only [Function.comp_apply]
      simp only [sumLaw] at b
      rw [show H i.1 + K i.1 - (H j.1 + K j.1) = E j.2 - E i.2 by linarith,
        resonance E t a e,one_mul]
    simp only [driven,sealed,if_neg e,mul_zero]
  simp only [driven,sealed,s _ _ b,ite_self,mul_zero]

theorem commute (label : B → L) (r : Table (A × B)) (q : Question m) :
    sealed label (expose H K t r q) = expose H K t (sealed label r) q := by
  funext i j
  by_cases e : label i.2 = label j.2 <;> simp [sealed,expose,Pulse.operate,Pulse.kick,e]

variable [Fintype O]

theorem per_difference (p g : Question m → O → ℝ) (a : ∀ i, Prob (g i))
    (c : ∀ i j, difference i = difference j → g i = g j) (d : Fin (m+m-1)) :
    ∑ i ∈ offsetSet d, hit difference p g i ≤ 1 := by
  by_cases h : ∃ i, difference i = d
  · obtain ⟨i,rfl⟩ := h
    unfold offsetSet hit
    rw [sum_comm,← (a i).total]
    refine sum_le_sum fun v _ => ?_
    by_cases l : ∃ j, difference j = difference i ∧ wins difference p j v
    · obtain ⟨j,w,b⟩ := l
      rw [sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,w⟩)]
      · rw [if_pos b,c _ _ w]
      intro x y z
      rw [if_neg (fun k => z (unique k b ((mem_filter.mp y).2.trans w.symm)))]
    rw [sum_eq_zero (fun j y => if_neg (fun k => l ⟨j,(mem_filter.mp y).2,k⟩))]
    exact (a i).pos _
  push Not at h
  simp [offsetSet,h]

variable [Fintype A] [Fintype B] [Fintype L]

theorem hidden_cap {r : Table (A × B)} (s : State r)
    (v : Invariant (sumLaw (fun x => H x + K x) E) r)
    {label : B → L} (a : sameWave E t label)
    (D : Detector (A × B) O) (p : Question m → O → ℝ) :
    score difference p (fun q => D.output (expose H K t r q)) ≤ capacity m (Fintype.card L) := by
  let g (q : Question m) := D.output (expose H K t (sealed label r) q)
  have x := per_difference p g
    (fun _ => D.valid (exposed_state _ _ _ (sealed_state _ s) _))
    (fun _ _ d => congrArg D.output (after_seal H K E t a v d))
  refine allocated _ (D.top _ _ (fun _ => exposed_state _ _ _ s _)) ?_
  intro d
  calc
    _ ≤ ∑ q ∈ offsetSet d, (Fintype.card L:ℝ)*hit difference p g q := by
      refine sum_le_sum fun q _ => ?_
      have l := pinch label (exposed_state H K t s q) (D.binary (univ.filter (wins difference p q))).yes
      rw [commute] at l
      unfold g
      rw [D.one_hit,D.one_hit]
      exact l
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (x d)
end Decision

end ClockNetwork.Intervene.Visibility
