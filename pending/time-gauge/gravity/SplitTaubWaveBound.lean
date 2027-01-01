import SplitTaubWave

/-! # Bounded homogeneous trace forces the amplitude of escaping axial metric modes to vanish -/
noncomputable section
namespace ADM.Split.TaubWave
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq)
open TraceWave
open Laplace (normalEdge)
variable {n : ℕ} {k : ℤ} {y : ℝ → Raw n}

variable {P : Tensor ℝ} {δ ε a b : ℝ}

/-- A bound on the trace alone controls the metric amplitude, irrespective
of the five traceless components of the homogeneous momentum. -/
theorem budget (hk : Nonalias n k) (hP : Sym P)
    (he : Allows (normalEdge 1) (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P)) :
    3 * (b^2 + newSq (mesh n) k * a^2) ≤ 2 * (diag P)^2 := by
  have hz := edge_zero he
  rw [edge_tensor hk δ ε a b hP, tensor_balance] at hz
  have hh : 0 ≤ pair (traceless P) (traceless P) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _
  linarith only [hh,hz]

theorem metric_decay {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {k : ι → ℤ} {a b δ ε : ι → ℝ} {P : ι → Tensor ℝ} {B : ℝ}
    (hk : Tendsto (fun j => |(k j : ℝ)|) l atTop)
    (hb : ∀ᶠ j in l, |(k j : ℝ) * mesh (n j)| ≤ Real.pi)
    (hc : ∀ᶠ j in l, (diag (P j))^2 ≤ B)
    (he : ∀ᶠ j in l, Nonalias (n j) (k j) ∧ Sym (P j) ∧
      Allows (normalEdge 1) (withMomentum (a j • cosMode (n j) (k j) (δ j))
        (b j • cosMode (n j) (k j) (ε j)) (P j))) :
    Tendsto a l (𝓝 0) := by
  have hw : Tendsto (fun j => newSq (mesh (n j)) (k j)) l atTop :=
    Dispersion.newSq_escape (hb.mono fun _ h => ⟨mesh_pos _,h⟩) hk
  have hs : Tendsto (fun j => a j ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => sq_nonneg _) ?_ (hw.const_div_atTop (2 * B / 3))
    filter_upwards [hc,he] with j ht hj
    rw [le_div_iff₀ (edge_positive hj.1)]
    linarith only [budget hj.1 hj.2.1 hj.2.2,ht,sq_nonneg (b j)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.sqrt_sq_eq_abs,
     Real.sqrt_zero, Real.norm_eq_abs] using hs.sqrt)

#print axioms budget
#print axioms metric_decay

end ADM.Split.TaubWave
