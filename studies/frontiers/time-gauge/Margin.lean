import Frontiers.time_gauge.extensions.Circle

/-! Quantify the error of every asymptotically constant prediction.
Convergence is required only of the predicted statistic. -/
namespace SizeRead
open Complex Filter Topology
noncomputable section

def swing (f : ℝ → Triple) (r : ℝ) :=
  Tendsto (fun s => ‖fringe (f s)‖) atTop (𝓝 r) ∧
  visits (fun s => score (f s)) r ∧ visits (fun s => score (f s)) (-r)

theorem oscillates {f : ℝ → Triple} {t : ℝ → ℝ} {z : ℂ}
    (c : ContinuousOn t (Set.Ici 1)) (run : Tendsto t atTop atBot)
    (lim : Tendsto (fun s => rotor (t s) * fringe (f s)) atTop (𝓝 z)) :
    swing f ‖z‖ := by
  have realVisits (a : ℝ) (h : |a| = ‖z‖) : visits (fun s => score (f s)) a := by
    obtain ⟨s,top,g⟩ := circle c run (g:=fun s => fringe (f s)) lim (w:=(a:ℂ))
      (by rw [norm_real,Real.norm_eq_abs,h])
    refine ⟨s,top,?_⟩
    simp_rw [score_eq]
    exact (continuous_re.tendsto _).comp g
  exact ⟨radius (t:=t) (g:=fun s => fringe (f s)) lim,
    realVisits _ (abs_of_nonneg (norm_nonneg _)),
    realVisits _ (by rw [abs_neg,abs_of_nonneg (norm_nonneg _)])⟩

theorem comparison {x y : ℝ → ℝ} {a b δ : ℝ} (v : visits x a)
    (c : Tendsto y atTop (𝓝 b)) (ok : ∀ᶠ s in atTop, |x s-y s| ≤ δ) :
    |a-b| ≤ δ := by
  obtain ⟨s,t,l⟩ := v
  exact le_of_tendsto (l.sub (c.comp t)).abs (t.eventually ok)

variable {f : ℝ → Triple} {r : ℝ} {y : ℝ → ℝ} {b δ : ℝ}

theorem unavoidable (v : swing f r) (c : Tendsto y atTop (𝓝 b))
    (ok : ∀ᶠ s in atTop, |score (f s)-y s| ≤ δ) :
    r + |b| ≤ δ := by
  have a := abs_le.mp (comparison v.2.1 c ok)
  have d := abs_le.mp (comparison v.2.2 c ok)
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith

theorem sufficient (v : swing f r) (c : Tendsto y atTop (𝓝 b))
    (lt : r + |b| < δ) :
    ∀ᶠ s in atTop, |score (f s)-y s| < δ := by
  filter_upwards [(v.1.add c.abs).eventually (gt_mem_nhds lt)] with s h
  rw [score_eq]
  exact (abs_sub _ _).trans_lt ((add_le_add (abs_re_le_norm _) le_rfl).trans_lt h)

theorem sharp (v : swing f r) (c : Tendsto y atTop (𝓝 b)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, |score (f s)-y s| < δ+ε) ↔
      r + |b| ≤ δ := by
  constructor
  · intro ok
    exact le_of_forall_pos_le_add fun ε hε =>
      unavoidable v c ((ok ε hε).mono fun _ h => h.le)
  · intro h ε hε
    exact sufficient v c (h.trans_lt (lt_add_of_pos_right _ hε))

theorem separates (v : swing f r) (hr : 0 < r) : ¬ fits f := by
  intro a
  obtain ⟨b,c⟩ := predicts a
  have bound := unavoidable v c (δ:=0) (Eventually.of_forall fun s => by simp)
  linarith [abs_nonneg b]

theorem constant_probe (a : Triple) (T : ℝ → ℝ) :
    ∀ s, score (turnBy (linearPhase (T s)) a) = score a := by
  intro s
  rw [score_eq,common,score_eq]

end
end SizeRead
