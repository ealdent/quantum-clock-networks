import GowdyVolumeUVSumBound

/-! # A strongly continuous, exactly composable infinite radiation propagator -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

open VolumeUVProduct (implement_id implement_comp implement_continuousAt)

def tower (k a b : ℝ) : Op Radiation := implement ground (dressed k a b) (admissible k a b)

theorem tower_self (k a : ℝ) (x : Radiation) : tower k a a x = x :=
  implement_id ground _ (admissible k a a) (dressed_self k a) x

theorem tower_zero (a b : ℝ) (x : Radiation) : tower 0 a b x = x :=
  implement_id ground _ (admissible 0 a b) (dressed_zero a b) x

theorem tower_comp (k a b c : ℝ) (x : Radiation) :
    tower k b c (tower k a b x) = tower k a c x :=
  implement_comp ground _ _ _ (admissible k a b) (admissible k b c)
    (admissible k a c) (dressed_comp k a b c) x

theorem tower_tendsto (k a b : ℝ) (x : Radiation) :
    Tendsto (fun J => cutoff ground (dressed k a b) J x) atTop (𝓝 (tower k a b x)) :=
  implement_tendsto ground _ (admissible k a b) x

abbrev Params := ℝ × ℝ × ℝ

theorem bare_continuousAt {p : Params} (hp : p.1 ≠ 0) (n : ℕ) (x : Oscillator) :
    ContinuousAt (fun z : Params => bare z.1 z.2.1 z.2.2 n x) p := by
  have ho : ContinuousAt (fun z : Params => omega z.1 n) p :=
    continuousAt_const.div continuousAt_fst hp
  refine ((localOp_continuous x).continuousAt.comp (f := fun z : Params =>
    (omega z.1 n,z.2)) (ho.prodMk_nhds continuousAt_snd)).congr ?_
  filter_upwards [continuousAt_fst.eventually_ne hp] with z hz
  exact (bare_apply hz _ _ _ _).symm

theorem dressed_continuousAt {p : Params} (hp : p.1 ≠ 0) (n : ℕ) (x : Oscillator) :
    ContinuousAt (fun z : Params => dressed z.1 z.2.1 z.2.2 n x) p := by
  have ho : ContinuousAt (fun z : Params => omega z.1 n) p :=
    continuousAt_const.div continuousAt_fst hp
  have ht : ContinuousAt (fun z : Params => theta (omega z.1 n) z.2.1 z.2.2) p := by
    unfold theta
    exact ContinuousAt.div (by fun_prop) (continuousAt_const.mul ho)
      (mul_ne_zero (by norm_num) (omega_ne hp n))
  exact (phase_cont.continuousAt.comp ht.neg).smul (bare_continuousAt hp n x)

theorem tower_continuousAt {p : Params} (hp : p.1 ≠ 0) (x : Radiation) :
    ContinuousAt (fun z : Params => tower z.1 z.2.1 z.2.2 x) p := by
  let F : Params → ℝ := fun z => |z.1| + |z.2.1| + |z.2.2|
  obtain ⟨d,hd,he⟩ := envelope (F p + 1)
  refine implement_continuousAt ground (fun z : Params => dressed z.1 z.2.1 z.2.2)
    (fun _ => admissible _ _ _) p (dressed_continuousAt hp) hd ?_ x
  have hc : ContinuousAt F p := by unfold F; fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show F p < F p + 1 by linarith))] with z hz
  change F z < F p + 1 at hz
  apply he <;> unfold F at hz ⊢ <;> linarith [abs_nonneg z.1, abs_nonneg z.2.1, abs_nonneg z.2.2]

theorem tower_times (k : ℝ) (x : Radiation) :
    Continuous (fun z : ℝ × ℝ => tower k z.1 z.2 x) := by
  by_cases h : k = 0
  · simp only [h,tower_zero]; exact continuous_const
  exact continuous_iff_continuousAt.mpr fun z =>
    (tower_continuousAt (p := (k,z)) h x).comp (f := fun r => (k,r))
      (continuousAt_const.prodMk_nhds continuousAt_id)

#print axioms tower
#print axioms tower_self
#print axioms tower_zero
#print axioms tower_comp
#print axioms tower_tendsto
#print axioms bare_continuousAt
#print axioms dressed_continuousAt
#print axioms tower_continuousAt
#print axioms tower_times

end ADM.Gowdy.VolumeUV
