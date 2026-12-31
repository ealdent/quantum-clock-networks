import TorusCanonicalOrder
import TorusCanonicalBank

/-! # Simultaneous control of all five finite indices -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

variable (L : ArrayClock p b s c a)

/-- An arbitrary finite price at each combination of reserve level,
polynomial degree, auxiliary band index, field cutoff and record length. -/
abbrev Price := ℕ → ℕ → ℕ → ℕ → ℕ → ℝ

def budgetAll (price : Price) (i j k : ℕ) :=
  ∑ l ∈ Finset.range (i+1), ∑ n ∈ Finset.range (i+1), |price i j k l n|

theorem budgetAll_le (price : Price) {i l n : ℕ} (j k : ℕ) (hl : l ≤ i) (hn : n ≤ i) :
    |price i j k l n| ≤ budgetAll price i j k := by
  have hl' := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  have hn' := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  exact (Finset.single_le_sum (f := fun v => |price i j k l v|) (fun _ _ => abs_nonneg _) hn').trans
    (Finset.single_le_sum
      (f := fun u => ∑ v ∈ Finset.range (i+1), |price i j k u v|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hl')

variable {P L} (R : Run P L)

/-- A per-run price can include the total number of outcomes and the cost of
an entire record. It can grow arbitrarily fast on the five integer inputs. -/
def Run.charge (price : Price) (h : ℝ) :=
  price (P.level h) (P.degree h) (P.band h) (R.cutoff h) (R.steps h)

variable (ρ w D L)

theorem affordable (hc : c ≠ 0) (price : Price) :
    ∃ (P : Apparatus ρ w D) (R : Run P L),
      Tendsto (fun h => h * R.charge price h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨i,j,k,hb,hp⟩ := Stationary.bank_expenses ρ w J D.labels D.sites
    D.captures (budgetAll price)
  let P : Apparatus ρ w D := ⟨i,j,k,hb⟩
  obtain ⟨R⟩ := run_exists P L hc
  refine ⟨P,R,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [R.order,(Metric.tendsto_nhds.mp hp ε he)] with h hh hε
  rw [Real.dist_eq,sub_zero,abs_mul] at hε ⊢
  exact (mul_le_mul_of_nonneg_left
    ((budgetAll_le price (P.degree h) (P.band h) hh.2 (hh.1.trans hh.2)).trans (le_abs_self _))
      (abs_nonneg _)).trans_lt hε

#print axioms budgetAll_le
#print axioms affordable

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
