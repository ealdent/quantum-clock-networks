import LapseShellMinimal

/-! # Ordinary position domains suffice for the moment hypotheses -/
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

/-- The vector lies in the domain of the position multiplier a.
No action of H on the product is requested. -/
def Available (x : State μ F) (a : Ω → ℝ) := ∃ y : State μ F, ∀ᵐ z ∂μ,
  y z = (a z:ℂ) • x z

namespace Available
variable {x : State μ F} {a b : Ω → ℝ}

theorem first (h : Available x a) : Integrable (fun z => a z * ρ x z) μ := by
  obtain ⟨y,hy⟩ := h
  refine (L2.integrable_inner (𝕜:=ℂ) x y).re.congr ?_
  filter_upwards [hy] with z hz
  have he : (⟪x z,x z⟫_ℂ).re = ρ x z := inner_self_eq_norm_sq (𝕜:=ℂ) _
  change (⟪x z, y z⟫_ℂ).re = _
  rw [hz,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]

theorem second (h : Available x a) : Integrable (fun z => a z ^ 2 * ρ x z) μ := by
  obtain ⟨y,hy⟩ := h
  exact (rho_int y).congr (rho_weight hy)

theorem pair (h : Available x (fun z => a z ^ 2)) (g : Available x b) :
    Integrable (fun z => |b z| * |a z| * ρ x z) μ := by
  have he : (fun z => |b z| * |a z| * ρ x z) =
      fun z => Real.sqrt ((a z ^ 2 * ρ x z) * (b z ^ 2 * ρ x z)) := by
    funext z
    rw [show a z ^ 2 * ρ x z * (b z ^ 2 * ρ x z) = (b z*a z*ρ x z)^2 by ring,
      Real.sqrt_sq_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ ρ x z from sq_nonneg _)]
  have hm : AEStronglyMeasurable (fun z => |b z| * |a z| * ρ x z) μ := by
    rw [he]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (h.first.aestronglyMeasurable.mul g.second.aestronglyMeasurable)
  refine (h.first.add g.second).mono' hm (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_abs,
    abs_of_nonneg (show 0 ≤ ρ x z from sq_nonneg _)]
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sq_nonneg (|a z| - |b z|),sq_abs (a z),sq_abs (b z),
    sq_nonneg (a z),sq_nonneg (b z)]

end Available

namespace Face
variable {κ β : ℝ}

theorem three_positions (hx : u.ψ.val ≠ 0) (h : Probe plane u v)
    (hp : ∀ z, (v z).Positive) (hm : ∀ z, (m z).Positive)
    (ha : ∀ z, 0 < (v z).A plane.primary)
    (hv : Available u.ψ.val (fun z => (v z).bound^2))
    (hj : Available u.ψ.val (fun z => (m z).trace))
    (hκ : κ ≠ 0) (hs : Probe.Law plane u v κ)
    (hl : plane.pulses.Local u) (hh : plane.Bracket u v m β) : False :=
  three (m:=fun z => (m z).traceBound (hm z)) hx h hp ha hv.first hκ hs hl
    (hv.pair hj) (β:=β) hh

open Wheeler

theorem positions_ADM (σ : Ω → Q) (hx : u.ψ.val ≠ 0)
    (h : Probe plane u (Smooth.vol ∘ σ))
    (hv : Available u.ψ.val (fun z => avg ((g (σ z)).v^2)))
    (hj : Available u.ψ.val (fun z => ∑ i, avg ((g (σ z)).b i i * (g (σ z)).v)))
    (hκ : κ ≠ 0) (hs : Probe.Law plane u (Smooth.vol ∘ σ) κ)
    (hl : plane.pulses.Local u)
    (hh : plane.Bracket u (Smooth.vol ∘ σ) (Smooth.weight ∘ σ) β) : False := by
  refine three_positions hx h (fun z => Smooth.vol_positive (σ z))
    (fun z => Smooth.weight_positive (σ z)) (fun z => plane.primary_ADM (σ z))
    ?_ ?_ hκ hs hl hh
  · change Available u.ψ.val (fun z => Motion.L (g (σ z)).v ^ 2)
    simp_rw [Motion.L_sq,←sq]
    exact hv
  · change Available u.ψ.val (fun z => ∑ i, avg (1 * ((g (σ z)).b i i * (g (σ z)).v)))
    simpa only [one_mul] using hj

end Face
end Torus
#print axioms Torus.Available.pair
#print axioms Torus.Face.three_positions
#print axioms Torus.Face.positions_ADM
end ADM.LapseShell
