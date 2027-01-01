import Weaklight
import Atomintime
import Nearnumber

/- **Solutions with one wave, counted by the number of its quanta.** `Weaklight.weak_light` gives solutions of the equation without time for finitely many waves. For a single wave they are written here with the number `n` of quanta, in the form `Nearnumber.Still`. For every small enough strength `l` of a single quantum there is a solution whose number of quanta `E / f` lies between two fixed positive multiples of `1 / l ^ 2` (`there_are`). So the field of the wave keeps its strength if `l` goes to zero. -/
namespace Onewave
open ContinuousLinearMap Nearnumber
open Waveclocks (energy)
open Asklight (acts)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A state of one wave, written with the number of its quanta.** -/
theorem counted {f E : ℝ} {h A : W →L[ℂ] W} {Φ : (Unit →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (plain : ∀ n, ((E - energy (fun _ : Unit => f) n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun _ => A) Φ n) : Still f h A E fun n => Φ (Finsupp.single () n) where
  one := by
    have inj : Function.Injective fun n : ℕ => (Finsupp.single () n : Unit →₀ ℕ) := Finsupp.single_injective ()
    refine (inj.hasSum_iff fun n hn => ?_).mpr one
    exact absurd ⟨n (), by ext; simp⟩ hn
  rule n := by
    have k := plain (Finsupp.single () n)
    rw [Waveclocks.energy_one, mul_comm] at k
    rw [k, acts, Fintype.sum_unique]
    simp only [PUnit.default_eq_unit, Finsupp.single_eq_same]
    rw [← Finsupp.single_tsub, ← Finsupp.single_add]
    push_cast
    rfl

/-- **There are such states with weak quanta and a wave of a fixed strength.** -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h : W →L[ℂ] W} (self : adjoint h = h) (d : W →L[ℂ] W) :
    ∃ a b l₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → W), Still f h ((l : ℂ) • d) E φ ∧ a ≤ l ^ 2 * (E / f) ∧ l ^ 2 * (E / f) ≤ b := by
  obtain ⟨R, cont, group, hh⟩ := Atomintime.has_law self
  obtain ⟨N, m, M, l₀, -, -, -, l00, -, all⟩ := Weaklight.weak_light (κ := Unit) (f := fun _ => f) (fun _ => f0) (fun k l kl => absurd (Subsingleton.elim k l) kl) cont group hh d (fun _ => 1) ⟨(), one_ne_zero⟩ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨(1 - 1 / 2) * (1 / 2) / (32 * Fintype.card Unit) / f, Cutstates.top (Fintype.card Unit) (1 / 2) 1 / f, l₀, by norm_num; positivity, div_pos ?_ f0, l00, fun l l0 le => ?_⟩
  · have : 0 < Real.log (16 / (1 / 2)) := Real.log_pos (by norm_num)
    unfold Cutstates.top
    positivity
  obtain ⟨E, Φ, low, high, plain, -, -, st⟩ := all l l0 le
  have l2 : 0 < l ^ 2 := by positivity
  simp only [mul_one] at plain
  refine ⟨E, _, counted st.one plain, ?_, ?_⟩
  · rw [← mul_div_assoc (l ^ 2) E f]
    refine div_le_div_of_nonneg_right ?_ f0.le
    have k := mul_le_mul_of_nonneg_left low l2.le
    have e : ∀ c : ℝ, l ^ 2 * (c * (1 / l ^ 2)) = c := fun c => by field_simp
    rwa [e] at k
  · rw [← mul_div_assoc (l ^ 2) E f]
    refine div_le_div_of_nonneg_right ?_ f0.le
    have k := mul_le_mul_of_nonneg_left high l2.le
    refine k.trans (le_of_eq ?_)
    unfold Cutstates.top
    field_simp

#print axioms counted
#print axioms there_are
end Onewave
