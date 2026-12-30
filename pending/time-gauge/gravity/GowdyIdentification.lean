import GowdyRecurrence
import GowdyExpansion

/-! # Identification by a fixed, scaled observation

The leading high-frequency variance is independent of the observation
area. A second-order statistic of the probability laws determines the
area even at resonant times. No single realization is assumed to supply
its own exact variances. -/
noncomputable section
namespace ADM.Gowdy.Signal
open UV Real Filter
open scoped Topology
set_option maxHeartbeats 900000

variable {s t u : ℝ}

/-- Stable under errors smaller than the second-order signal. -/
theorem envelope (hs : 0 < s) (ht : 0 < t) {f : ℕ → ℝ}
    (he : Tendsto (fun n => f n - signal s t n) atTop (𝓝 0)) :
    limsup f atTop = A s - A t := by
  have hd : Tendsto (fun n => f n - carrier s t n) atTop (𝓝 0) := by
    simpa only [sub_add_sub_cancel,zero_add] using he.add (error_limit hs ht)
  have hu (a : ℝ) (ha : A s - A t < a) : ∀ᶠ n in atTop, f n ≤ a := by
    filter_upwards [hd.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    have hpos : 0 ≤ A s := by unfold A; positivity
    have hc : carrier s t n ≤ A s - A t :=
      sub_le_sub (mul_le_of_le_one_right hpos (cos_le_one _)) le_rfl
    change f n - carrier s t n < a - (A s - A t) at hn
    linarith
  rw [Filter.limsup_eq]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_,hu _ (lt_add_one (A s - A t))⟩ ?_ ?_
  · intro a ha
    obtain ⟨j,hj,hcos⟩ := recurrent (2*(t-s))
    have hc : Tendsto (fun n => carrier s t (j n)) atTop (𝓝 (A s-A t)) := by
      simpa only [carrier,mul_one] using (hcos.const_mul (A s)).sub_const (A t)
    have hp : Tendsto (fun n => f (j n)) atTop (𝓝 (A s-A t)) := by
      simpa only [Function.comp_def,sub_add_cancel,zero_add] using (hd.comp hj).add hc
    exact le_of_tendsto hp (hj.eventually ha)
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    exact ⟨b,hu b hb,hb'⟩

theorem signal_limsup (hs : 0 < s) (ht : 0 < t) :
    limsup (signal s t) atTop = A s - A t :=
  envelope hs ht (by simp)

def read (s : ℝ) (p : ℕ → ℝ) :=
  √(1/(8*(A s - limsup (fun n => freq n^2*(p n-1)) atTop)))

theorem read_exact (hs : 0 < s) (ht : 0 < t) :
    read s (fun n => (scaled (freq n) s t).position) = t := by
  change √(1/(8*(A s - limsup (signal s t) atTop))) = t
  rw [signal_limsup hs ht,sub_sub_cancel,show 1/(8*A t) = t^2 by unfold A; field_simp,
    Real.sqrt_sq ht.le]

theorem injective (hs : 0 < s) (t u : ℝ) (ht : 0 < t) (hu : 0 < u)
    (he : ∀ n, (scaled (freq n) s t).position = (scaled (freq n) s u).position) :
    t = u := by
  have h := read_exact hs ht
  simp_rw [he] at h
  exact h.symm.trans (read_exact hs hu)

#print axioms envelope
#print axioms signal_limsup
#print axioms read_exact
#print axioms injective
end ADM.Gowdy.Signal
