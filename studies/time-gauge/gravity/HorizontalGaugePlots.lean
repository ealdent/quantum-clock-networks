import HorizontalGaugeNormal
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # A smooth-vector criterion for the disk hypothesis

The plot family is arbitrary. In the application it consists of finite
parameter smooth group families constant outside a compact set. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Slice.Pair MeasureTheory
open scoped ContDiff

namespace Disk
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Plots (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ∀ n : ℕ, Set ((Fin n → ℝ) → Op E)

def Smooth (P : Plots E) (x : E) : Prop :=
  ∀ n, ∀ U ∈ P n, ContDiff ℝ ∞ fun t => U t x

/-- A single bound per order and plot. The individual orbit curves
are checked, with no prior assumption on infinite sums. -/
def Uniform (P : Plots E) (v : ℕ → E) : Prop :=
  ∀ n, ∀ U ∈ P n, (∀ j, ContDiff ℝ ∞ fun t => U t (v j)) ∧
    ∃ M : ℕ → ℝ, ∀ (k j : ℕ) t, ‖iteratedFDeriv ℝ k (fun s => U s (v j)) t‖ ≤
      M k * ((1:ℝ)/2)^j

theorem smooth_series {P : Plots E} {v : ℕ → E} (hu : Uniform P v)
    (a : Coeff) (hs : Summable (fun j => a j • v j)) :
    Smooth P (∑' j, a j • v j) := by
  intro n U hU
  obtain ⟨hc,M,hm⟩ := hu n U hU
  let f (j : ℕ) := a j • (fun t => U t (v j))
  have he : (fun t => U t (∑' j, a j • v j)) = fun t => ∑' j, f j t := by
    funext t
    rw [(U t).map_tsum hs]
    exact tsum_congr fun j => map_smul _ _ _
  rw [he]
  have hb (k : ℕ) : Summable (fun j => ‖a‖ * (M k * ((1:ℝ)/2)^j)) :=
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_left (M k)).mul_left _
  apply contDiff_tsum (N:=⊤) (f:=f) (fun j => (hc j).const_smul (a j)) (fun k _ => hb k)
  intro k j t _
  unfold f
  rw [iteratedFDeriv_const_smul_apply ((contDiff_infty.mp (hc j) k).contDiffAt),norm_smul]
  exact (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm j) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hm k j t) (norm_nonneg _))

theorem disk_mem {P : Plots E} {v : ℕ → E} {D K : Submodule ℂ E}
    (hc : ∀ x ∈ K, Smooth P x → x ∈ D) (hk : IsClosed (K : Set E))
    (hv : ∀ j, v j ∈ K) (hs : Summable (fun j => ‖v j‖))
    (hu : Uniform P v) (a : Coeff) : (∑' j, a j • v j) ∈ D := by
  have ht : Summable (fun j => a j • v j) := by
    refine Summable.of_norm_bounded (hs.mul_left ‖a‖) (fun j => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)
  apply hc _ _ (smooth_series hu a ht)
  exact hk.mem_of_tendsto ht.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => K.sum_mem (fun j _ => K.smul_mem _ (hv j)))

end Disk
namespace Blocks
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : Blocks Ω E}
    {B : Ω → ℝ} {h : d.Observed μ B}
    {x : Lp ℂ 2 μ} {P : Disk.Plots (Lp ℂ 2 μ)}
    {D K : Submodule ℂ (Lp ℂ 2 μ)}

/-- The closed support subspace K need not be included in D. Only
its vectors smooth for the specified plots need belong to D. -/
theorem family_of_plots (hs : ∀ j, d.δ j ≤ ((1:ℝ)/4)^j)
    (hc : ∀ x ∈ K, Disk.Smooth P x → x ∈ D) (hk : IsClosed (K : Set (Lp ℂ 2 μ)))
    (hv : ∀ j, h.op j x ∈ K)
    (hu : Disk.Uniform P (fun j : ℕ => (2:ℂ)^j • h.op j x)) :
    Family h x D := by
  apply Disk.disk_mem hc hk (fun j => K.smul_mem _ (hv j)) _ hu
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right ‖x‖)
  rw [norm_smul,norm_pow,Complex.norm_ofNat]
  have hb : ‖h.op j x‖ ≤ ((1:ℝ)/4)^j * ‖x‖ := by
    refine ((h.op j).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (h.bound j).trans ((half_le_self (d.scale j).1.le).trans (hs j))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

end Blocks
#print axioms Disk.smooth_series
#print axioms Disk.disk_mem
#print axioms Blocks.family_of_plots
end ADM.MovingGauge.Horizontal
