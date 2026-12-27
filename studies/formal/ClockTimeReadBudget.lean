import Formal.ClockTimeReadEmbed

/-!
A budget permits some exact report if and only if a single prescribed slot, at any short positive delay, permits both reports uniformly under all required conservation laws.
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

attribute [-instance] Fintype.decidablePiFintype

variable {e : I ↪ J} {Y₀ : J → Z}


theorem available (b : Works F ρ a) (m : Fintype.card I ≤ n) :
    PhaseDrift.Possible (BandDetune.Unknown F) F ρ n :=
  ⟨I,_,m,a,b⟩

theorem budget (h : State ρ) (q : ExchangeRead.Short F s) (k : I) :
    PhaseDrift.Possible (BandDetune.Unknown F) F ρ (Fintype.card I) ↔
      Works F ρ (one k s) := by
  constructor
  · rintro ⟨J,c,m,a,b⟩
    obtain ⟨j,w⟩ := (single h q).mp ⟨a,b⟩
    obtain ⟨e,l⟩ := target m j k
    rw [← l]
    exact transport e h w
  exact fun b => available b le_rfl

theorem exact (h : State ρ) (I : Type) [Fintype I] :
    PhaseDrift.Possible (BandDetune.Unknown F) F ρ (Fintype.card I) ↔
      Varies F ρ I := by
  constructor
  · rintro ⟨J,c,m,a,b⟩
    obtain ⟨j,w⟩ := (single h (ExchangeRead.short F)).mp ⟨a,b⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le m
    exact varies h (transport e h w)
  intro b
  obtain ⟨a,w⟩ := (exists_schedule h).mpr b
  exact available w le_rfl

theorem interval_budget (h : State ρ) (p : ExchangeRead.Stationary H ρ)
    (l : s < t) (k : I) (b : ExchangeRead.Short F δ) :
    PhaseDrift.Possible (BandDetune.Origins F s t) F ρ (Fintype.card I) ↔
      Uniform F H ρ (one k δ) := by
  rw [BandDetune.any_interval h l,uniform h p,budget h b k]

theorem tiny (h : State ρ) (p : ExchangeRead.Stationary H ρ)
    (k : I) (u : 0 < δ) :
    ∃ s ∈ Set.Ioo 0 δ,
      PhaseDrift.Possible (BandDetune.Unknown F) F ρ (Fintype.card I) ↔
        Uniform F H ρ (one k s) := by
  let s := min (ExchangeRead.setting F) (δ/2)
  have a : 0 < s := lt_min (ExchangeRead.short F).1 (by positivity)
  have b := PhaseDrift.shrink (ExchangeRead.short F) a (min_le_left _ _)
  exact ⟨s,⟨a,lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩,
    (budget h b k).trans (uniform h p).symm⟩

end ClockNetwork.TimeRead
