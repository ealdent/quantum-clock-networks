import Formal.ClockInterveneLocalSchedule
import Formal.ClockInterveneWheel

/-! If every occupied level acquires an m-th root of unity per increment, arbitrarily many simultaneous copies can use the same m-dimensional outside system. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
open Ladder
variable (H : A → ℝ) (t : ℝ)

def periodic (m : ℕ) (ρ : Table A) :=
  ∀ i j, ρ i j ≠ 0 → ∃ n : ℕ, Pulse.wave (t*H i) = mode m n

theorem combine (m n l : ℕ) : mode m (n+l) = mode m n * mode m l := by
  rw [mode,mode,mode,← Pulse.wave_add]
  congr 1
  push_cast
  ring

theorem multiply {I : Type} (p : I → ℂ) (h : ∀ i, ∃ n : ℕ, p i = mode m n)
    (s : Finset I) : ∃ n : ℕ, ∏ i ∈ s, p i = mode m n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [mode,Pulse.wave]⟩
  | @insert i v e a =>
    obtain ⟨l,b⟩ := h i
    obtain ⟨n,c⟩ := a
    exact ⟨l+n,by rw [prod_insert e,b,c,combine]⟩

theorem closed (I : Type) [Fintype I] {ρ : Table A} (s : periodic H t m ρ) :
    periodic (energySum I H) t m (series I ρ) := by
  intro x y h
  rw [energySum,mul_sum,wave_sum]
  exact multiply (fun i => Pulse.wave (t*H (x i)))
    (fun i => s _ _ ((prod_ne_zero_iff.mp h) i (mem_univ _))) _

theorem separate_sum (I : Type) [Fintype I] (P Q : A → ℝ) :
    energySum I (P + Q) = energySum I P + energySum I Q := by
  funext x
  simp [energySum,sum_add_distrib]

theorem choose_register [NeZero m] {ρ : Table A} {t : ℝ} (u : t ≠ 0)
    (s : periodic H t m ρ) :
    ∃ f : ℝ → Fin m, compatible H (level t) f t ρ := by
  let R (x : ℝ) (j : Fin m) := Pulse.wave (t*level t j) = Pulse.wave (t*x)
  have a (x : ℝ) : ∃ i : Fin m, (∃ j : Fin m, R x j) → R x i := by
    by_cases h : ∃ j, R x j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose f b using a
  refine ⟨f,?_⟩
  intro i j h
  obtain ⟨n,k⟩ := s _ _ h
  apply b (H i)
  refine ⟨⟨n%m,Nat.mod_lt _ (NeZero.pos _)⟩,?_⟩
  unfold R
  rw [k,← Ladder.reduce (k := m) n,mode]
  congr 1
  dsimp [level]
  field_simp
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
