import ModularTime.WindingLower

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory Filter
open scoped Topology

def need (u v d f : ℝ) :=
  max (max |f*u| |f*v|) (max |f*d| |f*(d-u)|)

theorem cutoff (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v d : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ w : ℝ → ℝ, Integrable w μ ∧ (∀ᵐ f ∂μ, 0 ≤ w f) ∧
      (∫ f, w f ∂μ) ≤ 1/16 ∧ (∀ᵐ f ∂μ, w f < 1 → limited B u v d f) := by
  let w := fun (n : ℕ) (f : ℝ) => if (n:ℝ) < need u v d f then (1:ℝ) else 0
  have i : ∀ n, AEStronglyMeasurable (w n) μ := by
    intro n
    have m : Measurable (need u v d) := by unfold need; fun_prop
    exact (Measurable.ite (measurableSet_lt measurable_const m)
      measurable_const measurable_const).aestronglyMeasurable
  have j : ∀ n, ∀ᵐ f ∂μ, ‖w n f‖ ≤ 1 := fun n => Eventually.of_forall (fun f => by
    unfold w; split <;> simp)
  have l : ∀ᵐ f ∂μ, Tendsto (fun n => w n f) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro f
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))
      (need u v d f)] with n hn
    exact (if_neg (not_lt.mpr hn)).symm
  have r := tendsto_integral_of_dominated_convergence (μ := μ) (F := w)
    (f := fun _ => 0) (fun _ => 1) i (integrable_const _) j l
  rw [integral_zero] at r
  obtain ⟨n,h,hn⟩ := ((r.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))).and
    (eventually_ge_atTop (1:ℕ))).exists
  refine ⟨n,by exact_mod_cast hn,w n,Integrable.of_bound (i n) 1 (j n),?_,h.le,?_⟩
  · apply Eventually.of_forall
    intro f; unfold w; split <;> norm_num
  · apply Eventually.of_forall
    intro f p
    have z : need u v d f ≤ n := by
      by_contra! q
      simp [w,q] at p
    simpa [limited,need,max_le_iff,and_assoc] using z

end ModularTime.Windings

