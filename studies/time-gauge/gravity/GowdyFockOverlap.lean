import GowdyFidelity

/-! # Vacuum histories always retain nonzero overlap -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product UV
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

def comparisonStep (s t u : Time) (i : ℕ) : Step :=
  relative (transfer s t i) (transfer s u i)

def distanceExponent (s t u : Time) := ∑' i, loss (comparisonStep s t u i)

theorem comparison_det (s t u : Time) (i : ℕ) : (comparisonStep s t u i).det = 1 :=
  relative_det (determinant s t i) (determinant s u i)

theorem finite_loss (s t u : Time) :
    Summable (fun i => loss (comparisonStep s t u i)) :=
  loss_sum _ (relative_sum (determinant s t) (determinant s u)
    (covariant s t) (covariant s u))

theorem transport_overlap (s t u : Time) :
    ‖⟪transport s t vacuumKet,transport s u vacuumKet⟫_ℂ‖ =
      Real.exp (-distanceExponent s t u) := by
  have he (i : ℕ) :
      ‖⟪one s t i Position.h.val,one s u i Position.h.val⟫_ℂ‖ =
        Real.exp (-loss (comparisonStep s t u i)) :=
    (relative_overlap _ _ (determinant s t i) (determinant s u i)).trans
      (log_weight _ (comparison_det s t u i))
  have hi := overlap_exp (one_allowed s t) (one_allowed s u) _
    (finite_loss s t u).neg he
  rw [tsum_neg] at hi
  exact hi

theorem inner_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖⟪a • x,b • y⟫_ℂ‖ = ‖⟪x,y⟫_ℂ‖ := by
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,ha,hb,one_mul,one_mul]

def state (s t : Time) := evolution s t vacuumKet

theorem state_unit (s t : Time) : ‖state s t‖ = 1 :=
  ((evolution s t).norm_map _).trans unit

theorem state_overlap (s t u : Time) :
    ‖⟪state s t,state s u⟫_ℂ‖ = Real.exp (-distanceExponent s t u) := by
  obtain ⟨a,ha,h₁⟩ := evolution_phase s t
  obtain ⟨b,hb,h₂⟩ := evolution_phase s u
  rw [state,state,h₁,h₂,inner_phase _ _ ha hb,transport_overlap]

theorem nonorthogonal (s t u : Time) : 0 < ‖⟪state s t,state s u⟫_ℂ‖ :=
  (Real.exp_pos _).trans_eq (state_overlap s t u).symm

#print axioms finite_loss
#print axioms transport_overlap
#print axioms state_unit
#print axioms state_overlap
#print axioms nonorthogonal
end ADM.Gowdy.Fock
