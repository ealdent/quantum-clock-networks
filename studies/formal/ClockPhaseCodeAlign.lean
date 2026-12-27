import Formal.ClockPhaseCodeTies

/-!
A finite Fourier expansion at the surrogate phases attains
modulus one. Use the same grouped coefficients to find a large
peak of the actual phases, uniformly in the starting time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Storage Density
open scoped ComplexConjugate
variable {Y : Type} [Fintype Y] {ω ν : Y → ℝ}

def target (ν : Y → ℝ) (s : ℝ) (i : Y) := rotation (ν i) s

theorem aligned (ν : Y → ℝ) (s : ℝ) (m : ℕ) :
    ‖Density.wave (move ν m) (coefficient m (target ν s)) s‖ = 1 := by
  rw [← expansion,norm_pow,Density.amplitude,norm_prod]
  simp only [target,mid,show ∀ x : ℂ, (x+x)/2 = x by intro x; ring,mod_one,prod_const_one,one_pow]

theorem selected (h : Compatible ω ν) {δ : ℝ} (b : δ ≤ 1) (p : 0 ≤ δ)
    {n : ℕ} (d : ((2*n:ℕ)+1:ℝ)^Fintype.card Y * (1-δ^2/4)^n < 1) (s : ℝ) :
    ∃ x, (1-δ^2/4)^n <
      ‖grouped (move ω (2*n)) (coefficient (2*n) (target ν s)) x‖ := by
  apply substantial (collisions h _) _ _ (aligned ν s _)
  · exact pow_nonneg (by nlinarith) _
  simpa [Box] using d

theorem approach (h : Compatible ω ν) (s : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ,
      ∃ t ∈ Set.Icc T (T+L), ∀ i, ‖rotation (ω i) t - rotation (ν i) s‖ < ε := by
  let δ := min ε 1
  have b : 0 < δ := lt_min p zero_lt_one
  obtain ⟨n,d⟩ := Density.order (Fintype.card Y) b (min_le_right ε 1)
  obtain ⟨x,l⟩ := selected h (min_le_right ε 1) b.le d s
  let μ := move ω (2*n)
  let c := coefficient (2*n) (target ν s)
  refine ⟨lengthFor (fun x : Set.range μ => x.val) x,?_,?_⟩
  · exact sum_nonneg fun _ _ => FiniteDial.delay_nn _
  intro T
  obtain ⟨t,w,m⟩ := peak Subtype.val_injective (grouped μ c) x T
  rw [original] at m
  dsimp only [μ,c] at m
  rw [← expansion] at m
  have g (i : Y) : ‖target ν s i‖ = 1 := mod_one _ _
  exact ⟨t,w,fun i => (Density.close g b (l.trans_le m) i).trans_le (min_le_left ε 1)⟩

end ClockNetwork.PhaseCode
