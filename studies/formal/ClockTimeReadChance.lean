import Formal.ClockTimeReadProfile

/-!
Allow an arbitrary two-outcome effect, one missed sign and even one favorable origin. This permissive definition captures all possible exact opportunities.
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


def Lucky (K : (Z → ℂ) → Prop) (F : Z → ℝ) (ρ : Mat Z) (a : I → ℝ) :=
  ∃ (M : Operator (I → Z)) (f : Bool), Effect M ∧
    (∀ e, K e → Batch.chance M F ρ a e (!f) = 0) ∧
    ∃ e, K e ∧ 0 < Batch.chance M F ρ a e f

def Works (F : Z → ℝ) (ρ : Mat Z) (a : I → ℝ) :=
  Lucky (BandDetune.Unknown F) F ρ a

theorem interval (h : State ρ) (l : s < t) :
    Lucky (BandDetune.Origins F s t) F ρ a ↔ Works F ρ a := by
  constructor
  · rintro ⟨M,f,b,z,e,⟨v,_,g⟩,p⟩
    exact ⟨M,f,b,BandDetune.whole h b l z,e,⟨v,g⟩,p⟩
  rintro ⟨M,f,b,z,e,g,p⟩
  refine ⟨M,f,b,?_,BandDetune.somewhere h b l g p⟩
  rintro d ⟨v,_,u⟩
  exact z d ⟨v,u⟩

theorem reduce :
    Works F ρ a ↔ ∃ f, SliceRead.Possible (PhaseDrift.frequency F) (plain ρ I)
        (profile F a (!f)) (profile F a f) := by
  constructor
  · rintro ⟨M,f,b,z,e,⟨v,rfl⟩,p⟩
    rw [lift] at p
    exact ⟨f,M,b,fun t => by rw [← lift]; exact z _ ⟨t,rfl⟩,v,p⟩
  rintro ⟨f,M,b,z,v,p⟩
  refine ⟨M,f,b,?_,_,⟨v,rfl⟩,by rwa [lift]⟩
  rintro e ⟨t,rfl⟩
  rw [lift,z t]

theorem criterion (h : State ρ) :
    Works F ρ a ↔ SliceRead.Conflict (PhaseDrift.frequency F) (plain ρ I) (ratio F a) := by
  rw [reduce]
  constructor
  · rintro ⟨f,b⟩
    have e := SliceRead.need (Batch.state h I) (unit F a (!f)) (unit F a f) b
    cases f
    · exact SliceRead.reverse e
    exact e
  intro b
  exact ⟨true,(SliceRead.criterion (Batch.state h I) (unit F a false) (unit F a true)).mpr b⟩

theorem rank_test (h : State ρ) :
    Works F ρ a ↔ SliceRead.Jump (PhaseDrift.frequency F) (plain ρ I) (ratio F a) :=
  (criterion h).trans SliceRead.jump

end ClockNetwork.TimeRead
