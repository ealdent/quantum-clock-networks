import TorusCanonicalModeFinite

/-! # One cutoff cost for the full signal subspace -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
theorem Frame2.common {x y : ↥neutral} {m : ℕ} (V : Frame2 x y m) :
    ∃ U : Finset AllOcc, ∀ (u : ℂ × ℂ) μ, (V.send u).val μ ≠ 0 → μ ∈ U := by
  obtain ⟨S,hS⟩ := V.es
  obtain ⟨T,hT⟩ := V.fs
  refine ⟨S ∪ T,fun u μ hm => Classical.byContradiction fun hk => hm ?_⟩
  change u.1 • V.e.val μ + u.2 • V.f.val μ = 0
  simp [hS μ (fun h => hk (Finset.mem_union_left _ h)),
    hT μ (fun h => hk (Finset.mem_union_right _ h))]

abbrev Expense := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → AllOcc → ℝ

variable (D L)

theorem finite_bill (price : Expense) (i j k : ℕ) :
    ∃ C : ℝ, ∀ n m l : ℕ, n ≤ i → m ≤ i → l ≤ i →
      ∀ (u : ℂ × ℂ) μ, ((pair F D L i m).send u).val μ ≠ 0 →
        |price i j k l m n μ| ≤ C := by
  choose S hS using fun m : ℕ => (pair F D L i m).common
  let A (m : ℕ) : Price := fun i j k l n => ∑ μ ∈ S m, |price i j k l m n μ|
  refine ⟨∑ m ∈ Finset.range (i+1), |budgetAll (A m) i j k|,?_⟩
  intro n m l hn hm hl u μ hμ
  have h₁ : |price i j k l m n μ| ≤ A m i j k l n :=
    Finset.single_le_sum (f:=fun ν => |price i j k l m n ν|)
      (fun _ _ => abs_nonneg _) (hS m u μ hμ)
  exact h₁.trans ((le_abs_self _).trans ((budgetAll_le (A m) j k hl hn).trans
    ((le_abs_self _).trans (Finset.single_le_sum
      (f:=fun v => |budgetAll (A v) i j k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))))

#print axioms Frame2.common
#print axioms finite_bill

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
