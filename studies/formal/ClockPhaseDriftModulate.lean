import Formal.ClockPhaseDriftSupport

/-!
The same diagonal drift acts on all copies. A tuple
sees one phase rotation at its summed drift frequency.
A second arbitrary common phase can be expressed relative
to any fixed unit-phase calibration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


omit [Fintype Z] in
theorem modulate (F : Z → ℝ) (a : I → ℝ) (f : Bool)
    (d e : Z → ℂ) (u : I → Z → ℂ) :
    emit (schedule F a f (d*e)) u =
      fun x => tag e x * emit (schedule F a f d) u x := by
  funext x
  simp only [emit,Batch.phase,tag,schedule,Pi.mul_apply,prod_mul_distrib]
  ring

omit [Fintype Z] in
theorem rotate (F G : Z → ℝ) (a : I → ℝ) (f : Bool)
    (d : Z → ℂ) (t : ℝ) (u : I → Z → ℂ) :
    emit (schedule F a f (start G t d)) u =
      fun x => spin (frequency G x * t) * emit (schedule F a f d) u x := by
  rw [Batch.start,modulate]
  simp only [tag,ExchangeRead.phase,frequency,sum_mul,spin_sum]

omit [Fintype Z] in
theorem adjust (g : UnitPhases d) (e : Z → ℂ) : d * (e / d) = e := by
  funext i
  have u : d i ≠ 0 := norm_ne_zero_iff.mp (by rw [g];exact one_ne_zero)
  rw [Pi.mul_apply,Pi.div_apply,mul_div_cancel₀ _ u]

abbrev width (G : Z → ℝ) (I : Type) [Fintype I] :=
  (bins (frequency (I:=I) G)).card

-- A bounded batch requires separation only on tuples of that length.
def ResolvesOn (G : Z → ℝ) (ρ : Mat Z) (I : Type) [Fintype I] :=
  ∀ {x y : I → Z}, Live ρ x → Live ρ y →
    frequency G x = frequency G y → ∀ e, tag e x = tag e y

theorem force_at (h : State ρ) (b : Effect M) (p : UnitPhases d)
    (c : ResolvesOn G ρ I) (q : ExchangeRead.Short (frequency (I:=I) G) s)
    (z : ∀ k : Fin (width G I), Batch.chance M F ρ a (start G (sample s k) d) f = 0) :
    ∀ e, UnitPhases e → Batch.chance M F ρ a e f = 0 := by
  intro e r
  refine (Batch.zero h (Batch.unit F a f r) b).mpr ?_
  intro u
  rw [← adjust p e,modulate]
  refine cover q ?_ ?_
  · intro k
    have y := (Batch.zero h (Batch.unit F a f (unit_start G (sample s k) p)) b).mp (z k) u
    rw [rotate] at y
    exact y
  intro x y m n l
  exact c (populated m) (populated n) l _

theorem force (h : State ρ) (b : Effect M) (p : UnitPhases d)
    (c : Resolves G ρ) (q : ExchangeRead.Short (frequency (I:=I) G) s)
    (z : ∀ k : Fin (width G I), Batch.chance M F ρ a (start G (sample s k) d) f = 0) :
    ∀ e, UnitPhases e → Batch.chance M F ρ a e f = 0 :=
  force_at h b p (fun u v => c u v) q z

end ClockNetwork.PhaseDrift
