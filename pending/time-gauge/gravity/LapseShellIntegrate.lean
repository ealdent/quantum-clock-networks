import LapseShellEdge
import LapseShellMinimal

/-! # Passing pointwise Fourier budgets through a general Born law -/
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

namespace Face
variable {d : ℕ} {f : Face d}

/-- The domination is required for every finite partial sum. Nonintegrable
terms are harmless for this upper bound (the Bochner integral defaults to zero).
The intended weak bracket has integrable terms by the spatial product rule. -/
theorem dominated {B : Ω → ℝ} (hB : Integrable B μ) {f : ℕ → Ω → ℝ}
    (h : ∀ z (s : Finset ℕ), (∑ n ∈ s, |f n z|) ≤ B z) :
    Summable (fun n => |∫ z, f n z ∂μ|) := by
  classical
  let g n z := if Integrable (f n) μ then |f n z| else (0:ℝ)
  have hi (n : ℕ) : Integrable (g n) μ := by
    by_cases he : Integrable (f n) μ
    · simpa only [g,if_pos he] using he.abs
    · simp only [g,if_neg he]; exact integrable_zero _ _ _
  have hl (n : ℕ) : |∫ z, f n z ∂μ| ≤ ∫ z, g n z ∂μ := by
    by_cases he : Integrable (f n) μ
    · simpa only [g,if_pos he,Real.norm_eq_abs] using norm_integral_le_integral_norm (f n) (μ:=μ)
    · simp [g,he,integral_undef he]
  apply summable_of_sum_le (c:=∫ z, B z ∂μ) (fun _ => abs_nonneg _)
  intro s
  refine (Finset.sum_le_sum (fun n _ => hl n)).trans ?_
  rw [←integral_finset_sum s (f:=g) (fun n _ => hi n)]
  refine integral_mono (integrable_finset_sum _ (fun n _ => hi n)) hB ?_
  intro z
  refine le_trans (Finset.sum_le_sum ?_) (h z s)
  intro n _
  unfold g
  split
  · exact le_rfl
  · exact abs_nonneg _

def E (A : Volume) (n : ℕ) := Probe.energy line 0 A (ray n)

theorem E_eq (A : Volume) (n : ℕ) :
    E A n = (A.A (line.waves.c (ray n)))^2 + (A.A (line.waves.s (ray n)))^2 := by
  rw [E,Probe.energy,pow_zero,one_mul]

theorem E_nonneg (A : Volume) (n : ℕ) : 0 ≤ E A n := by rw [E_eq]; positivity

theorem total (A : Volume) {g : ℕ → ℕ} (hg : Function.Injective g) (s : Finset ℕ) :
    ∑ n ∈ s, E A (g n) ≤ 2 * A.bound^2 := by
  have he := Probe.unweighted line A (s.image (ray ∘ g))
  rw [Finset.sum_image (ray_injective.comp hg).injOn] at he
  exact he

theorem cost_summable (h : Probe line u v) {N : R} (hn : line.pulses.pulse N)
    (hv : Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ) :
    Summable (line.pulses.cost u N) := by
  let f (n : ℕ) z := E (v z) n * ρ (u.H N u.ψ) z
  have hs : Summable (fun n => |∫ z, f n z ∂μ|) := by
    apply dominated (hv.const_mul 2)
    intro z s
    have hρ : 0 ≤ ρ (u.H N u.ψ) z := sq_nonneg _
    simp only [f,abs_mul,abs_of_nonneg (E_nonneg _ _),abs_of_nonneg hρ,←Finset.sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (total _ (g:=id) Function.injective_id _) hρ
  apply hs.congr
  intro n
  let c := line.waves.c (ray n)
  let s := line.waves.s (ray n)
  have he : f n =ᵐ[μ] fun z => ρ (u.base N c) z + ρ (u.base N s) z := by
    filter_upwards [rho_weight (h.back N hn c),rho_weight (h.back N hn s)] with z hc hs
    rw [hc,hs]
    unfold f; rw [E_eq,add_mul]
  rw [integral_congr_ae he,integral_add (rho_int _) (rho_int _),rho_norm,rho_norm,
    abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rfl

end Face
end Torus
#print axioms Torus.Face.dominated
#print axioms Torus.Face.cost_summable
end ADM.LapseShell
