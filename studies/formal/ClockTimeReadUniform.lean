import Formal.ClockTimeReadChance

/-!
An available report can always be made time-independent, honest on both signs and compatible with energy conservation on each slot separately.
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


def Allowed (F H : Z → ℝ) (M : Operator (I → Z)) :=
  Commute (Epoch.law (PhaseDrift.frequency F)) (mat M) ∧
    ∀ k, Commute (Epoch.law (fun x : I → Z => H (x k))) (mat M)

def Uniform (F H : Z → ℝ) (ρ : Mat Z) (a : I → ℝ) :=
  ∃ U : Bool → Operator (I → Z), Reservoir.POVM (Abstain.record U) ∧
    (∀ b, Allowed F H (Abstain.record U b)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ f t, Batch.chance (U f) F ρ a (ExchangeRead.phase F t) (!f) = 0 ∧
      r ≤ Batch.chance (U f) F ρ a (ExchangeRead.phase F t) f

omit [Fintype Z] in
theorem slot (p : ExchangeRead.Stationary H ρ) (k : I) :
    ExchangeRead.Stationary (fun x : I → Z => H (x k)) (plain ρ I) := by
  intro x y e
  exact p _ _ (fun w => e (prod_eq_zero (mem_univ k) w))

theorem attain (h : State ρ) (p : ExchangeRead.Stationary H ρ) (b : Works F ρ a) :
    Uniform F H ρ a := by
  obtain ⟨U,g,m,l,d,r,c,v⟩ := SliceRead.measure (Batch.state h I)
    (unit F a false) (unit F a true) ((criterion h).mp b)
  refine ⟨U,g,fun k => ⟨(m k).1,fun i => (m k).2 _ (slot p i)⟩,r,c,fun f t => ?_⟩
  rw [lift,lift]
  cases f
  · exact ⟨d t,(v t).2⟩
  exact ⟨l t,(v t).1⟩

theorem simple (b : Uniform F H ρ a) : Works F ρ a := by
  obtain ⟨U,g,_,r,c,v⟩ := b
  refine ⟨U true,true,(Abstain.proper.mpr g).1 true,?_,_,⟨0,rfl⟩,c.trans_le (v true 0).2⟩
  rintro e ⟨t,rfl⟩
  exact (v true t).1

theorem uniform (h : State ρ) (p : ExchangeRead.Stationary H ρ) :
    Uniform F H ρ a ↔ Works F ρ a :=
  ⟨simple,attain h p⟩

end ClockNetwork.TimeRead
