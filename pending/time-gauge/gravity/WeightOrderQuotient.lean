import WeightOrderShifts

/-! # Total volume in a square-positive quotient

The quotient can be any linear realization with the prescribed square
norms. The last result tests an arbitrary vector in the adjoint domain
against the dense polynomial image, allowing unbounded symmetric operators.
-/
noncomputable section
namespace ADM.Quantum.Weight
open Wheeler HJ OrderTest
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

variable {G : L → Prop} {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {j : ↥(domain G) →ₗ[ℂ] K}

/-- A realization may be degenerate and the target may be incomplete. -/
def Realizes (ℓ : ↥(domain G) →ₗ[ℂ] ℂ) (j : ↥(domain G) →ₗ[ℂ] K) : Prop :=
  ∀ p : domain G, ℓ (square p) = ((‖j p‖^2:ℝ):ℂ)

namespace Realizes

theorem squares (h : Realizes ℓ j) : SquarePositive ℓ := fun p => ⟨_,sq_nonneg _,h p⟩

theorem null (h : Realizes ℓ j) {p : domain G} (hp : ℓ (square p) = 0) : j p = 0 := by
  rw [h,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at hp
  exact hp

theorem volume_null (h : Realizes ℓ j) (hs : TwoShifts ℓ) (hv : G metric.v)
    (p : domain G) : j (times (label hv) p) = 0 := by
  have e : square (times (label hv) p) = times (label hv) (times (label hv) (square p)) := by
    apply OrderTest.ext
    intro z
    simp only [square,times_val,adj_val,label_val,map_mul,Complex.conj_ofReal]
    ring
  apply h.null
  rw [e,hs.volume_ideal hv h.squares]

theorem volume_matrix_element (h : Realizes ℓ j) (hs : TwoShifts ℓ) (hv : G metric.v)
    (u : K) (p : domain G) : ⟪u,j (times (label hv) p)⟫_ℂ = 0 := by
  rw [h.volume_null hs hv,inner_zero_right]

/-- Any adjoint value is zero. In particular every symmetric extension of
volume multiplication vanishes throughout its own domain. -/
theorem volume_adjoint (h : Realizes ℓ j) (hs : TwoShifts ℓ) (hv : G metric.v)
    (hd : DenseRange j) (u w : K)
    (he : ∀ p : domain G, ⟪u,j (times (label hv) p)⟫_ℂ = ⟪w,j p⟫_ℂ) : w = 0 := by
  have e : (fun y : K => ⟪w,y⟫_ℂ) = fun _ => (0:ℂ) :=
    hd.equalizer (continuous_const.inner continuous_id) continuous_const
      (funext fun p => (he p).symm.trans (h.volume_matrix_element hs hv u p))
  exact inner_self_eq_zero.mp (congrFun e w)

end Realizes

theorem evalAt_realizes {r : L → ℝ} (h : Consistent G r) :
    Realizes (evalAt h) (evalAt h) := fun p => evalAt_square h p.property

#print axioms Realizes.squares
#print axioms Realizes.null
#print axioms Realizes.volume_null
#print axioms Realizes.volume_matrix_element
#print axioms Realizes.volume_adjoint
#print axioms evalAt_realizes
end ADM.Quantum.Weight
