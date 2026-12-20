import Formal.ClockHorizonComparison

/-!
The quantifiers separate short-interval accuracy from the accuracy guaranteed on all real dates. One bound works against any two-input delay and any effect.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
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

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


open Filter Topology

theorem large_rank (a : 0 < η) (b : 0 < ε) (τ : ℝ) :
    ∀ᶠ r : ℕ in atTop, let d := BandRead.lengthFor r
      ∃ D : ℕ, let F := Freq d D
               let ρ := band d r
               let M := report d r
               Ladder (QuadraticLadder.left d D) (QuadraticLadder.right d D) η ∧
               State ρ ∧ ExchangeRead.Stationary (H d D) ρ ∧
               Effect M ∧ Conserves M (H d D) ∧
               ¬Commute (Epoch.law (Epoch.gather F)) (mat M) ∧
               (∀ t, |t| ≤ τ → ∀ f,
                 1-ε < ExchangeRead.win M F ρ t BandFilter.delay f) ∧
               (∀ s c : ℝ, ∀ T : Operator (Site d × Site d), Effect T →
                 ∃ t ∈ Set.Ico c (c+EpochPeriod.length D), ∃ f,
                   ExchangeRead.win T F ρ t s f < 1/2+ε) := by
  have k := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 2
  filter_upwards [eventually_ge_atTop 4,k.eventually (gt_mem_nhds b)] with r h g
  obtain ⟨D,d,w,q,z,c,u,x,y⟩ := comparison h a τ
  refine ⟨D,d,w,q,z,c,u,fun t e f => ?_,fun s r₀ T e => ?_⟩
  · exact lt_trans (sub_lt_sub_left g _) (x t e f)
  obtain ⟨t,l,f,v⟩ := y s r₀ T e
  refine ⟨t,l,f,v.trans_lt ?_⟩
  change 2/(r:ℝ) < ε at g
  rw [show 2/(r:ℝ) = 1/r+1/(r:ℝ) by ring] at g
  linarith

theorem vanishes (d : ℕ) : Tendsto (size d) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop _

theorem grows (p : 4 ≤ r) :
    Tendsto (limit (BandRead.lengthFor r) r) atTop atTop := by
  let d := BandRead.lengthFor r
  have q : 4*r ≤ d := BandRead.large (by omega)
  have g := positive (by omega : 3 ≤ d)
  apply tendsto_atTop.2
  intro x
  filter_upwards [eventually_gt_atTop (2*radius d*r),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop
      (x*(2*radius d*r)))] with D a b
  have v : x ≤ scale d r D := (le_div_iff₀
    (by positivity : (0:ℝ) < 2*radius d*r)).mpr b
  exact v.trans (bracket (by omega) (by omega) (narrow (by omega) a) (family p a).2.1).1

end ClockNetwork.Horizon
