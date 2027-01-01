import LapseShellPosition

/-! # Nonzero charge for the ADM volume covector

The factor 3/4 is the coefficient of the double commutator. It already
includes the two orderings of the two positions. -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Position
variable (h : Position u v)

include h in
theorem read_int (p : R) : Integrable (fun z => (v z).A p * ρ u.ψ.val z) μ := by
  have hi := (L2.integrable_inner (𝕜:=ℂ) u.ψ.val (u.F p u.ψ.val)).re
  refine hi.congr ?_
  filter_upwards [h.mark p] with z hz
  have he : (⟪u.ψ.val z,u.ψ.val z⟫_ℂ).re = ρ u.ψ.val z :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  change (⟪u.ψ.val z,u.F p u.ψ.val z⟫_ℂ).re = _
  rw [hz,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]

include h in
theorem read_pos (hx : u.ψ.val ≠ 0) :
    0 < ∫ z, (v z).A 1 * ρ u.ψ.val z ∂μ := by
  have hp : 0 ≤ᵐ[μ] fun z => (v z).A 1 * ρ u.ψ.val z :=
    Eventually.of_forall fun z => mul_nonneg (v z).pos.le (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro he
  have hh := (integral_eq_zero_iff_of_nonneg_ae hp (h.read_int 1)).mp he.symm
  apply hx
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hh] with z hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (v z).pos.ne'))

def gamma (κ : ℝ) (x : State μ F) (v : Ω → Volume)
    (h : ∀ p, Integrable (fun z => (v z).A p * ρ x z) μ) : R →+ ℝ where
  toFun p := (-3/8:ℝ) * κ * (∫ z, (v z).A p * ρ x z ∂μ)
  map_zero' := by simp
  map_add' p q := by
    simp only [map_add,add_mul]
    rw [integral_add (h p) (h q),mul_add]

/-- κ = ℏ² for the unrescaled normal. This fixes only a weak
double commutator of volume insertions on ψ. -/
def Symbol (κ : ℝ) (u : Study R (State μ F)) (v : Ω → Volume) : Prop :=
  ∀ p, u.mixed 1 p ⟨u.F p u.ψ.val,u.keeps p⟩ =
    (3/4:ℝ) * κ * (∫ z, (v z).A (p*p) * ρ u.ψ.val z ∂μ)

include h in
theorem contact {κ : ℝ} (hx : u.ψ.val ≠ 0) (hk : κ ≠ 0)
    (hs : u.Symmetric modes) (hσ : Symbol κ u v) :
    ∃ b > 0, (u.table modes).Contact b := by
  let Γ := gamma κ u.ψ.val v h.read_int
  have hu : u.Kinetic Γ := by
    intro p
    rw [hσ]
    change _ = -2 * ((-3/8:ℝ) * κ * _)
    ring
  have hb : Γ 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hk) (h.read_pos hx).ne'
  exact ⟨_,abs_pos.mpr hb,u.contact_of_kinetic modes hs hu⟩

end Position
end Torus
#print axioms Torus.Position.read_pos
#print axioms Torus.Position.contact
end ADM.LapseShell
