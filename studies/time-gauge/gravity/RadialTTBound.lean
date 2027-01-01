import RadialTTAction

/-! # Every finite-action extension pays the radial boundary cost -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

variable {f : ℝ → ℝ} {L : ℝ}

theorem increases {s : ℝ} {g g' : ℝ → ℝ}
    (h : ∀ r, s < r → HasDerivAt g (g' r) r)
    (u : ∀ r, s < r → 0 ≤ g' r) : MonotoneOn g (Ioi s) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi s)
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (h _ (interior_subset hx)).hasDerivWithinAt) ?_
  exact fun _ hx => u _ (interior_subset hx)

theorem action_mono (ha : 0 < a) (h : Smooth f) (k : ℝ) :
    MonotoneOn (action k a f) (Ioi 0) := by
  apply increases (fun _ hr => action_rate ha hr h k)
  intro r _
  unfold density
  positivity

def cost (k a : ℝ) (f : ℝ → ℝ) (r : ℝ) := action k a f r + boundary k f r

theorem cost_rate (hk : 0 < k) (ha : 0 < a) (h : Smooth f) (hr : 0 < r) :
    HasDerivAt (cost k a f) (defect k f r) r := by
  have e := (action_rate ha hr h k).add (boundary_rate hk hr (h.diff r hr))
  rwa [add_sub_cancel] at e

theorem cost_mono (hk : 0 < k) (ha : 0 < a) (h : Smooth f) :
    MonotoneOn (cost k a f) (Ioi 0) := by
  apply increases (fun _ hr => cost_rate hk ha h hr)
  intro r _
  unfold defect
  positivity

theorem cap (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 L)) (hr : 0 < r) : action k a f r ≤ L := by
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop r] with x hx
  exact action_mono ha h k hr (hr.trans_le hx) hx

theorem cost_le (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 L)) (hr : 0 < r) : cost k a f r ≤ L := by
  by_contra! ht
  let d := k*(cost k a f r - L)
  have hd : 0 < d := mul_pos hk (sub_pos.mpr ht)
  have u (x : ℝ) (hx : r < x) : d ≤ density k f x := by
    have hp := hr.trans hx
    apply le_trans _ (control hk hp f)
    apply mul_le_mul_of_nonneg_left _ hk.le
    have e : cost k a f r ≤ cost k a f x := cost_mono hk ha h hr hp hx.le
    exact sub_le_iff_le_add.mpr (e.trans (by
      rw [cost,add_comm _ (boundary _ _ _)]
      exact add_le_add_left (cap ha h hl hp) _))
  have m : MonotoneOn (fun x => action k a f x - d*x) (Ioi r) := by
    have e (x : ℝ) (hx : r < x) : HasDerivAt (fun x => action k a f x - d*x)
        (density k f x-d) x := by
      simpa only [mul_one] using (action_rate ha (hr.trans hx) h k).sub
        ((hasDerivAt_id' x).const_mul d)
    exact increases e (fun x hx => sub_nonneg.mpr (u x hx))
  have e := tendsto_id.const_mul_atTop hd
  obtain ⟨x,hx,u⟩ := ((eventually_gt_atTop (r+1)).and
    (e.eventually (eventually_gt_atTop (L-(action k a f (r+1)-d*(r+1)))))).exists
  have hb : r < r+1 := by linarith
  have t := m hb (hb.trans hx) hx.le
  have t' := cap ha h hl (hr.trans (hb.trans hx))
  change L - _ < d*x at u
  linarith

theorem cost_start (k a : ℝ) (f : ℝ → ℝ) : cost k a f a = boundary k f a := by
  simp [cost,action]

theorem lower_bound (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 L)) : coefficient k a * (f a)^2 ≤ L := by
  change boundary k f a ≤ L
  rw [← cost_start]
  exact cost_le hk ha h hl ha

#print axioms cost_mono
#print axioms cost_le
#print axioms lower_bound

end ADM.Quantum.HJ.RadialTT
