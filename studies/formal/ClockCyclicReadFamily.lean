import Formal.ClockCyclicReadSupremum

/-!
Separate exact conclusive cost, guaranteed direction performance and perfect tick count at the same prescribed purity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


def Capacity (m : ℕ) (ρ : Mat (Site d)) :=
  TickLimit.Calibrated (BandClock.total d) (TickLimit.list m (localClock d) ρ (π/m)) ∧
  ∀ (J : Type) [Fintype J] (a : J → Site d → ℂ), (∀ j, UnitPhases (a j)) →
    ∀ T, TickLimit.Reads T (fun j => rotate (a j) ρ) → Fintype.card J ≤ m

def Example (P : ℝ) (r m : ℕ) :=
  let d := r*m
  let F := localClock d
  let H := BandClock.total d
  ∃ ρ : Mat (Site d), State ρ ∧ ExchangeRead.Stationary H ρ ∧ Private ρ ∧
    purity ρ = P ∧ ρ.rank = r ∧ Capacity m ρ ∧ Robust F H ρ (π/m) (rate P m) ∧
    ∀ n : ℕ, OrbitRead.Achievable H F ρ n ↔ r+1 ≤ n

theorem family (p : 0 < r) (q : 1 < m) (h : Law w) (a : ∀ i, 0 < w i)
    (g : squareMass w = P) : Example P r m := by
  have e : r < r*m := by simpa using Nat.mul_lt_mul_of_pos_left q p
  have l : 0 < m := Nat.zero_lt_of_lt q
  have v := robust p l rfl h
  rw [g] at v
  exact ⟨source (r*m) w,state (p.trans e) e.le h,stationary _ _,private_clocks h _,
    (purity_source (p.trans e) e.le w).trans g,rank p e a,
    ⟨calibrated p l rfl h,fun _ _ _ b _ c => count p l rfl h a b c⟩,v,cost p e h a⟩

theorem fixed (a : 0 < P) (b : P ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ m, 1 < m → Example P r m := by
  obtain ⟨r,p,w,g,h,e⟩ := choose a b
  exact ⟨r,p,fun _ q => family p q g h e⟩

open Filter Topology

theorem growing (a : 0 < P) (b : P < 1) (q : 1 < m) :
    ∀ᶠ r : ℕ in atTop, Example P r m := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (1/P))] with r u
  have t : (1:ℝ) < r := lt_trans ((one_lt_div a).mpr b) u
  have h : 0 < r := by exact_mod_cast (zero_lt_one.trans t)
  obtain ⟨w,g,k,l⟩ := interpolate ⟨0,h⟩ t ((div_lt_iff₀ a).mp u).le b
  exact family h q g k l

theorem separation (a : 0 < P) (b : P < 1) (e : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ceiling P - δ < rate P m ∧
      ∀ᶠ r : ℕ in atTop, Example P r m := by
  filter_upwards [eventually_gt_atTop 1,(limit P).eventually
    (lt_mem_nhds (sub_lt_self _ e))] with m q h
  exact ⟨h,growing a b q⟩

end ClockNetwork.CyclicRead
