import Formal.ClockOffsetTrialEnergy

/-!
The sharp Rayleigh quotient on the orthogonal
complement exists for every pair of normalized sources.
The register needs a second pointer label, so d ≥ 2.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (q : Profile) (j : ZMod d)

theorem trial_cost (z : Policy d) (h : j ≠ 0) :
    cost A B (trial A B q j z) = q.level * weight (trial A B q j z) := by
  rw [trial_mass,mul_left_comm,cost,weight,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [trial_row,← mode_cost A B q j p h,rowCost,mul_sum]
  exact sum_congr rfl fun a _ => by rw [scaled,smul_mass]

variable (φ ψ : Source d)
def orthogonalEnergies : Set ℝ :=
  {r | ∃ u, 0 < weight u ∧ dot (prepare A B φ ψ) u = 0 ∧
    energy A B φ ψ u = r * weight u}

theorem sharp_gap (h : weight φ = 1) (k : weight ψ = 1) (hd : 2 ≤ d) :
    IsLeast (orthogonalEnergies A B φ ψ) q.level := by
  constructor
  · letI : Fact (1 < d) := ⟨hd⟩
    have hj : (1:ZMod d) ≠ 0 := one_ne_zero
    refine ⟨trial A B q 1 (inputs φ ψ),?_,orth_trial A B q 1 _ _ hj,?_⟩
    · rw [trial_mass,inputs_weight,h,k,mul_one,one_mul]
      exact q.size_pos
    rw [trial_sources A B q 1 φ ψ h k,trial_cost A B q 1 _ hj]
  rintro s ⟨u,a,b,e⟩
  have r := stability A B φ ψ u h k q
  rw [b,map_zero,sub_zero,e] at r
  exact le_of_mul_le_mul_right r a

theorem preparation_gap (h : weight φ = 1) (k : weight ψ = 1) (hd : 2 ≤ d) :
    ∃ t : ℝ, cubic t = 0 ∧ 133801737490/10^12 ≤ t ∧ t ≤ 133801737491/10^12 ∧
      IsLeast (orthogonalEnergies A B φ ψ) t ∧
      ∀ u, t * (weight u - Complex.normSq (dot (prepare A B φ ψ) u)) ≤ energy A B φ ψ u := by
  obtain ⟨r⟩ := profile_exists
  refine ⟨r.level,?_,r.low,r.high,sharp_gap A B r φ ψ h k hd,
    fun u => stability A B φ ψ u h k r⟩
  have u : (r.level-1)*cubic r.level*r.r = 0 := by
    unfold cubic
    linear_combination
      (r.level^3-6*r.level^2+8*r.level-2)*(-r.root) +
      (2*r.level^2-8*r.level+4)*r.side - (2*r.level-2)*r.join + 2*r.endpt
  exact (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right r.root_pos.ne')).resolve_left
    (sub_ne_zero.mpr r.below.ne)

end ClockNetwork.Offset
