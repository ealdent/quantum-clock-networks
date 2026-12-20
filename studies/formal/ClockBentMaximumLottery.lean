import Formal.ClockBentMaximumOptimal

/-!
Randomization over finitely many delays, shifts of the unknown origin and arbitrary binary effects cannot improve the optimal guarantee on any full period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


theorem lottery (p : 0 < r) (q : r ≤ d) (u : 2*QuadraticLadder.radius d < D)
    {w : I → ℝ} (e : ∀ i, 0 ≤ w i) (k : ∑ i, w i = 1) (v s : I → ℝ) (c : ℝ)
    {T : I → Operator (Site d × Site d)} (g : ∀ i, Effect (T i)) :
    let F := Freq d D
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      EpochPeriod.both w T F (band d r) v s t ≤ optimal d r D ∧
      ∃ f, ExchangeRead.chance w T F (band d r) (fun j => t+v j) s f ≤ optimal d r D := by
  have y := BandClock.source p q
  obtain ⟨l,b,_⟩ := QuadraticLadder.package (p.trans_le q) u (lt_add_one _)
  have x : EpochPeriod.trade y (Freq d D) w s ≤ optimal d r D := by
    calc
      _ ≤ ∑ i, w i * optimal d r D := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (e i)
        rw [QuadraticLadder.value u p q]
        exact upper d r (by omega) (s i)
      _ = _ := by rw [← sum_mul,k,one_mul]
  obtain ⟨t,z,r₀,f,r₁⟩ := EpochPeriod.lottery (EpochPeriod.menu l b)
    (by omega) (Nat.succ_pos _) y g e v s c
  exact ⟨t,z,r₀.trans x,f,r₁.trans x⟩

theorem no_ticks (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) (s : ℝ) :
    ¬ ∃ M, TickLimit.Reads M (TickLimit.list m (Freq d D) (band d r) s) := by
  have a : 0 < r := by omega
  have b : 0 < m := by omega
  obtain ⟨x,y⟩ := BandMaximum.threshold a b h
  intro v
  have t := (TickLimit.clock (BandClock.source a x) (QuadraticLadder.stationary d D r)
    (Freq d D) s b y.le).1.mpr v
  rw [QuadraticLadder.pure a x] at t
  have w := (upper d r u s).trans_lt (strict p q h u)
  rw [guarantee,BandMaximum.rate,t] at w
  exact w.ne (by ring)

end ClockNetwork.BentMaximum
