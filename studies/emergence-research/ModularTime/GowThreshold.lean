import ModularTime.GowBudget

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
theorem flat_coefficient (p : 0 < t) :
    Tendsto (fun n => (1-base t n)/(tick n)^2) atTop (𝓝 (1/(8*t^2))) := by
  have d := rate_limit t
  have i := (tendsto_const_nhds (x:=(1:ℝ))).div
    ((((d.add_const 1).mul d).const_mul (4*t^2))) (by positivity)
  rw [show 4*t^2*((1+1)*1)=8*t^2 by ring] at i
  refine i.congr (fun n => ?_)
  have a := tick_pos n
  have b := rate_pos (tick n) t
  have w : (rate (tick n) t-1)*(rate (tick n) t+1)=(tick n)^2/(4*t^2) := by
    rw [mul_comm,← sq_sub_sq,rate_sq,q]
    field_simp
    ring
  change 1/(4*t^2*((rate (tick n) t+1)*rate (tick n) t))=_
  unfold base reference
  field_simp at w ⊢
  linarith only [w]

theorem no_flat (p : 0 < t) : ¬close (fun _ => 1) (base t) :=
  fun b => (by positivity : (1:ℝ)/(8*t^2) ≠ 0) (b.coefficient (flat_coefficient p))

theorem cubic_failure (p : 0 < t) : ¬ finiteCost (launchCost t) := by
  intro a
  apply no_flat p
  unfold close
  apply a.dominate 1
  refine Eventually.of_forall (fun n => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  unfold base reference launchCost
  have h := rate_pos (tick n) t
  have j := mul_nonneg (sq_nonneg (rate (tick n) t-1)) (sub_nonneg.mpr (rate_one (tick n) t))
  field_simp
  linarith only [j]

/-- The same exact massless reference at every candidate area passes
precisely the subcubic budgets. Even the complete state is identical
in the common scaled description at the observation slices. -/
theorem launch_iff (p : 0 < t) (r : ℝ) :
    budget r (launchCost t) ↔ r < 3 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun g => cubic_failure p (budget.cubic.mp (h.lower g)))
  · intro h
    exact budget.power (by norm_num; linarith) (launch_bound p)

theorem any_preparation {w u : Waves} {z y p : ℝ}
    (i : 0 < z) (j : 0 < y) (a : 0 < s) (b : 0 < t)
    (f : 3 ≤ p) (hw : budget p (fun n => (w n).excess z))
    (hu : budget p (fun n => (u n).excess y))
    (e : close (w.powers s) (u.powers t)) : s=t :=
  intrinsic i j a b (budget.cubic.mp (hw.lower f)) (budget.cubic.mp (hu.lower f)) e
end ModularTime.Gowdy

