import Formal.ClockTimeReadUniform

/-!
All schedules reduce to varying one slot. Its delay can be arbitrarily short. A circuit must lie in a single sum sector and see two different slot energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}


def Varies (F : Z → ℝ) (ρ : Mat Z) (I : Type) [Fintype I] :=
  ∃ S : Finset (I → Z), Circuit (plain ρ I) S ∧ SliceRead.Flat (PhaseDrift.frequency F) S ∧
    ∃ k, ¬SliceRead.Flat (fun x => F (x k)) S

def one (k : I) (s : ℝ) (i : I) : ℝ := if i = k then s else 0

omit [Fintype Z] in
theorem singled (F : Z → ℝ) (k : I) (s : ℝ) (x : I → Z) :
    ratio F (one k s) x = doublePhase s true (F (x k)) := by
  rw [doubled,prod_eq_single_of_mem k (mem_univ _)]
  · simp [one]
  intro i _ b
  simp [one,b,doublePhase,signed,spin,rotation]

theorem varies (h : State ρ) (b : Works F ρ a) : Varies F ρ I := by
  obtain ⟨S,c,m,e⟩ := (criterion h).mp b
  refine ⟨S,c,m,?_⟩
  by_contra! d
  apply e
  intro x p y q
  rw [doubled,doubled]
  exact prod_congr rfl fun i _ => congrArg _ (d i x p y q)

theorem delay (h : State ρ) (p : ExchangeRead.Short F s) (b : Varies F ρ I) :
    ∃ k : I, Works F ρ (one k s) := by
  obtain ⟨S,c,m,k,e⟩ := b
  refine ⟨k,(criterion h).mpr ⟨S,c,m,fun d => e ?_⟩⟩
  intro x u y v
  by_contra n
  have t := d x u y v
  rw [singled,singled] at t
  exact separates p n true t

theorem single (h : State ρ) (p : ExchangeRead.Short F s) :
    (∃ a : I → ℝ, Works F ρ a) ↔ ∃ k : I, Works F ρ (one k s) :=
  ⟨fun ⟨_,m⟩ => delay h p (varies h m),fun ⟨k,m⟩ => ⟨one k s,m⟩⟩

theorem exists_schedule (h : State ρ) :
    (∃ a : I → ℝ, Works F ρ a) ↔ Varies F ρ I := by
  rw [single h (ExchangeRead.short F)]
  exact ⟨fun ⟨_,m⟩ => varies h m,delay h (ExchangeRead.short F)⟩

end ClockNetwork.TimeRead
