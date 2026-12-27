import Formal.ClockQuadraticLadderPurity

/-!
A delay-independent bound on the fair success and on the difference of the probabilities of any one flag.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}


def bound (d r : ℕ) : ℝ := 1/(r:ℝ)-1/d

theorem ceiling (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s c : ℝ)
    {M : Operator (Site d × Site d)} (a : Effect M) :
    let F := Freq d D
    let w := (1+bound d r)/2
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      ExchangeRead.fair M F (band d r) t s ≤ w ∧
      ∃ f, ExchangeRead.win M F (band d r) t s f ≤ w := by
  obtain ⟨t,k,b,f,e⟩ := (window u p q s c).2 _ a
  have m := contrast p q (Freq d D) s
  exact ⟨t,k,b.trans (by unfold bound;linarith),f,e.trans (by unfold bound;linarith)⟩

def flag (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :=
  BinaryStates.probability M (ExchangeRead.twins F ρ t s f)

theorem flag_score (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :
    ExchangeRead.fair M F ρ t s =
      (1 + flag M F ρ t s true - flag M F ρ t s false)/2 := by
  simp only [flag,ExchangeRead.fair,ExchangeRead.win,if_true,Bool.false_eq_true,if_false]
  ring

theorem period (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s c : ℝ)
    {M : Operator (Site d × Site d)} (a : Effect M) :
    let g := flag M (Freq d D) (band d r)
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      g t s true - g t s false ≤ bound d r := by
  obtain ⟨t,h,w,_⟩ := ceiling u p q s c a
  rw [flag_score] at w
  exact ⟨t,h,by linarith⟩

theorem invariant {M : Operator (Z × Z)}
    (h : Commute (Epoch.law (Epoch.gather F)) (mat M)) (ρ : Mat Z) (s t c : ℝ) (f : Bool) :
    flag M F ρ t s f = flag M F ρ c s f := by
  rw [flag,flag,← Epoch.pair_time _ _ t,← Epoch.pair_time _ _ c,Epoch.held h,Epoch.held h]

theorem constrained (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s t : ℝ)
    {M : Operator (Site d × Site d)} (a : Effect M)
    (h : Commute (Epoch.law (Epoch.gather (Freq d D))) (mat M)) :
    flag M (Freq d D) (band d r) t s true - flag M (Freq d D) (band d r) t s false ≤
      bound d r := by
  obtain ⟨v,_,w⟩ := period u p q s 0 a
  rw [invariant h _ _ t v,invariant h _ _ t v false]
  exact w

end ClockNetwork.QuadraticLadder
