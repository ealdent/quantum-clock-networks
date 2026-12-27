import Formal.ClockOffsetNorm

/-!
Calibrate the interaction in operator norm, independent
of ring length and tick count. The upper energy is an
actual eigenvalue for every pair of normalized inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (q : Top)
variable (h : weight φ = 1) (k : weight ψ = 1)
include h k

theorem form_bound (u : Space d X → ℂ) :
    (dot u (law A B φ ψ u)).re ≤ q.level * weight u := by
  rw [implements,Complex.ofReal_re]
  exact penalty_bound A B φ ψ u h k q

theorem norm_exact (hd : 2 ≤ d) :
    Witness.BoundedBy (law A B φ ψ) (q.level^2) ∧
      ∃ u, 0 < weight u ∧ Eigen (law A B φ ψ) q.level u := by
  have s := symmetric A B φ ψ
  have t : 0 < q.level := by linarith [q.low]
  have p := positive A B φ ψ
  have b := form_bound A B φ ψ q h k
  refine ⟨norm_ceiling _ _ s t p b,?_⟩
  letI : Fact (1 < d) := ⟨hd⟩
  let v := signal A B 0 1
  have hv : weight v = 1 := signal_unit ..
  have e : dot (initialState A B) v = 0 := by
    simpa only [add_zero] using orth_pointer A B 1 0 0 one_ne_zero
  obtain ⟨α,m,w⟩ := perpendicular_exists φ hd
  obtain ⟨β,n,y⟩ := perpendicular_exists ψ hd
  refine ⟨highState A B q v (inputs α β),?_,at_ceiling _ _ s t p b _ ?_⟩
  · rw [high_weight A B q v _ hv,inputs_weight]
    exact mul_pos (mul_pos w y) q.nonzero
  rw [implements,Complex.ofReal_re,saturate A B q v φ ψ α β hv e m n]

theorem calibration (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {b : ℝ | 0 ≤ b ∧ Witness.BoundedBy ((a:ℂ) • law A B φ ψ) (b^2)}
      (a*q.level) := by
  obtain ⟨r,u,g,v⟩ := norm_exact A B φ ψ q h k hd
  have l : 0 ≤ a*q.level := mul_nonneg ha (by linarith [q.low])
  constructor
  · refine ⟨l,fun x => ?_⟩
    rw [LinearMap.smul_apply,smul_mass,Complex.normSq_ofReal,← sq,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (r x) (sq_nonneg _)
  rintro b ⟨y,f⟩
  have z := f u
  rw [LinearMap.smul_apply,show law A B φ ψ u = _ from v,smul_smul,← Complex.ofReal_mul,
    smul_mass,Complex.normSq_ofReal,← sq] at z
  nlinarith [le_of_mul_le_mul_right z g]

end ClockNetwork.Offset
