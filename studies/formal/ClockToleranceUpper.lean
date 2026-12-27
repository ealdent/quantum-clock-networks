import Formal.ClockToleranceTable

/-!
The physical upper bound permits any finite reference.
Each effect conserves all sharp baseline laws and has
commutator norm at most ε under the joint flat law.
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

def accepted :=
  (∀ p, Apparatus.Effect (M p) ∧ Sharp L (M p) ∧
    Witness.BoundedBy (residual L (M p)) (ε^2)) ∧
      ∑ p, M p = 1

def unitPrice := 2*n d*(gain L)^2
def limit := ε^2 / unitPrice L
def bound := curve (n d) (limit L ε)

include d2 in
theorem unit_pos : 0 < unitPrice L := by
  have a : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have b := positive_n d2
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (div_ne_zero L.active a))

include d2 in
theorem limit_nn : 0 ≤ limit L ε :=
  div_nonneg (sq_nonneg _) (unit_pos d2 L).le

variable (m : accepted L M ε)
include m in
theorem holds : admissible L (fun _ : Unit => Meter.ket 0) (fun _ => Meter.ket 0) M :=
  ⟨fun p => ⟨(m.1 p).1,(m.1 p).2.1,fun _ => base L _ (m.1 p).2.1⟩,m.2⟩

include d2 h m in
theorem upper : success L r M ≤ bound L ε := by
  let P := prob L r M
  have c := holds L M ε m
  have a : ∀ p q, 0 ≤ P p q := Universal.positive L _ _ r M c
  have z : ∀ q, ∑ p, P p q = 1 := certain L _ _ r h M c
  have g (p : Choice d) : spend p (P p) ≤ limit L ε := by
    rw [limit,le_div_iff₀ (unit_pos d2 L),mul_comm]
    exact necessary d2 L _ (m.1 p).2.1 (m.1 p).1 r h p (m.1 p).2.2
  exact (scalar (positive_n d2) (limit_nn d2 L ε)).2 ⟨table d2 P a z,table_cost d2 P a z g,rfl⟩

end ClockNetwork.Tolerance
