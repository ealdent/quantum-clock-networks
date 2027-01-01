import GowdyCauchyBand

/-! # Gluing regular representatives on the positive-area half-plane -/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real Filter
open scoped Interval Topology
set_option maxHeartbeats 700000

variable {s t ε δ : ℝ}

private theorem above (hs : ε < s) (ht : ε < t) {r : ℝ} (hr : r ∈ [[0,t-s]]) :
    ε < s+r := by
  rcases le_total 0 (t-s) with h|h
  · rw [uIcc_of_le h] at hr
    linarith [hr.1]
  · rw [uIcc_of_ge h] at hr
    linarith [hr.1]

private theorem along_t {f g : Field} (h : ∀ u : ℝ, ε < u → ∀ x : ℝ, f (u,x) = g (u,x))
    (ht : ε < t) (x : ℝ) : dt f (t,x) = dt g (t,x) := by
  have e : (fun u => f (u,x)) =ᶠ[𝓝 t] (fun u => g (u,x)) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact h u hu x
  exact e.deriv_eq

private theorem along_x {f g : Field} (h : ∀ x : ℝ, f (t,x) = g (t,x)) (x : ℝ) :
    dx f (t,x) = dx g (t,x) :=
  congrArg (fun j : ℝ → ℝ => deriv j x) (funext h)

namespace Data
variable (d : Data)

theorem piece_agree (he : 0 < ε) (hd : 0 < δ)
    (hes : ε < s) (hds : δ < s) (het : ε < t) (hdt : δ < t) (x : ℝ) :
    d.piece s ε (t,x) = d.piece s δ (t,x) := by
  apply congrArg Complex.re
  apply evolution_local _ (fun _ _ => rfl) (fun _ _ => rfl)
  intro q hq
  rw [guard_eq he q (above hes het hq), guard_eq hd q (above hds hdt hq)]

/-- The chosen cutoff at a positive point is half the smaller endpoint.
All differential claims use a single fixed representative on a neighborhood. -/
def y (s : ℝ) (q : ℝ × ℝ) : ℝ := d.piece s (min s q.1 / 2) q

private theorem cutoff (hs : 0 < s) (ht : 0 < t) :
    0 < min s t / 2 ∧ min s t / 2 < s ∧ min s t / 2 < t := by
  exact ⟨by positivity, by linarith [min_le_left s t], by linarith [min_le_right s t]⟩

theorem y_eq (he : 0 < ε) (hes : ε < s) (het : ε < t) (x : ℝ) :
    d.y s (t,x) = d.piece s ε (t,x) := by
  obtain ⟨h,h₁,h₂⟩ := cutoff (he.trans hes) (he.trans het)
  exact d.piece_agree h he h₁ hes h₂ het x

theorem y_t (he : 0 < ε) (hes : ε < s) (het : ε < t) (x : ℝ) :
    dt (d.y s) (t,x) = dt (d.piece s ε) (t,x) :=
  along_t (fun _ h => d.y_eq he hes h) het x

theorem y_c2 (hs : 0 < s) : Smooth2 (d.y s) := by
  intro q hq
  obtain ⟨h,h₁,h₂⟩ := cutoff hs (show 0 < q.1 from hq)
  apply ContDiffAt.contDiffWithinAt
  apply (d.piece_c2 s h).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const (@continuous_fst ℝ ℝ _ _)).mem_nhds h₂] with r hr
  exact d.y_eq h h₁ hr r.2

theorem y_initial (hs : 0 < s) (x : ℝ) :
    d.y s (s,x) = √s * d.g x ∧ dt (d.y s) (s,x) = (d.p x + d.g x/2)/√s := by
  obtain ⟨h,h₁,h₂⟩ := cutoff hs hs
  rw [d.y_eq h h₁ h₂, d.y_t h h₁ h₂]
  exact d.piece_initial s h x

theorem y_wave (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    dt (dt (d.y s)) (t,x) = dx (dx (d.y s)) (t,x) - 1/(4*t^2) * d.y s (t,x) := by
  obtain ⟨h,h₁,h₂⟩ := cutoff hs ht
  rw [along_t (fun _ hu => d.y_t h h₁ hu) h₂, along_x (along_x (d.y_eq h h₁ h₂)),
    d.y_eq h h₁ h₂]
  exact d.piece_eq s h h₂ x

theorem y_period (hp : d.Circle) (hs : 0 < s) : Periodic (d.y s) := by
  intro t ht x
  obtain ⟨h,h₁,h₂⟩ := cutoff hs ht
  rw [d.y_eq h h₁ h₂,d.y_eq h h₁ h₂]
  exact d.piece_period hp s h t x

/-- Finite speed of propagation on the spatial cover. -/
theorem y_local (d' : Data) (s t x : ℝ)
    (hg : EqOn d.g d'.g (Icc (x-|t-s|) (x+|t-s|)))
    (hp : EqOn d.p d'.p (Icc (x-|t-s|) (x+|t-s|))) :
    d.y s (t,x) = d'.y s (t,x) := by
  apply congrArg Complex.re
  apply evolution_local (fun _ _ => rfl)
  · intro r hr
    simp only [G, hg hr]
  · intro r hr
    simp only [H, hg hr, hp hr]

end Data
#print axioms Data.piece_agree
#print axioms Data.y_eq
#print axioms Data.y_t
#print axioms Data.y_c2
#print axioms Data.y_initial
#print axioms Data.y_wave
#print axioms Data.y_period
#print axioms Data.y_local
end ADM.Gowdy.Cauchy
