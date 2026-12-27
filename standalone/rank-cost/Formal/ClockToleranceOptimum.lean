import Formal.ClockToleranceRealization

/-!
Exact uniform pair-guessing frontier for per-outcome
commutator bounds. The reference does not improve
the score. A randomized direct reading suffices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y)
variable (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ)

include d2 in
theorem allowed (S : Scheme (n d)) (z : S.cost ≤ limit L ε) :
    accepted L (fun p => detector S p X Y) ε := by
  have a : price L S.cost ≤ ε^2 :=
    (mul_comm (unitPrice L) S.cost).le.trans ((le_div_iff₀ (unit_pos d2 L)).mp z)
  exact ⟨fun p => ⟨effect S p,sharp S p L,fun v =>
    (sufficient L S p v).trans (mul_le_mul_of_nonneg_right a (weight_nn _))⟩,total _⟩

include d2 h in
theorem best :
    IsGreatest {z | ∃ N, accepted L N ε ∧ success L r N = z} (bound L ε) := by
  obtain ⟨S,v,e⟩ := (scalar (positive_n d2) (limit_nn d2 L ε)).1
  refine ⟨⟨_,allowed d2 L ε S v,(scored L r h S).trans e⟩,?_⟩
  rintro _ ⟨N,g,rfl⟩
  exact upper d2 L r h N ε g

include d2 in
theorem threshold : bound L ε = 1 ↔ 2*n d*(L.a/(d:ℝ))^2 ≤ ε^2 := by
  rw [bound,perfect_iff (positive_n d2) (limit_nn d2 L ε),
    limit,le_div_iff₀ (unit_pos d2 L),one_mul]
  rfl

include d2 h in
theorem perfect (b : 0 ≤ ε) :
    (∃ N, accepted L N ε ∧ success L r N = 1) ↔
    Real.sqrt (2*n d)*|L.a|/d ≤ ε := by
  have p : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have g := positive_n d2
  rw [← sq_le_sq₀ (by positivity) b,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    sq_abs,mul_div_assoc,← div_pow,← threshold d2 L ε]
  obtain ⟨e,m⟩ := best d2 L r h ε
  constructor
  · intro j
    obtain ⟨S,_,v⟩ := (scalar (positive_n d2) (limit_nn d2 L ε)).1
    exact le_antisymm (v.ge.trans (S.max_hit g.le)) (m j)
  intro z
  rwa [z] at e

end ClockNetwork.Tolerance
