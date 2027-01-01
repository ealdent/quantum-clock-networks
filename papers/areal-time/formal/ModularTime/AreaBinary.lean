import ModularTime.AreaSupport

/-! A known pair of candidate labels. The shared-state and
independent-preparation experiments can genuinely differ. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Real Cov
set_option maxHeartbeats 950000

variable {I : Type*} [Fintype I] {w : I → ℝ} {r E : ℝ}

theorem omega_comm (w u v : I → ℝ) : omega w u v = omega w v u := by
  unfold omega
  apply sum_congr rfl
  intro i _
  rw [← neg_sub (v i) (u i)]
  unfold rootGap
  rw [neg_div,Real.sinh_neg]
  ring

theorem omega_nonneg (hw : ∀ i, 0 ≤ w i) (u v : I → ℝ) :
    0 ≤ omega w u v := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

def succeeds {T : Type*} (w : I → ℝ) (u : T → I → ℝ) (v : T → ℝ) (E r : ℝ) :=
  ∃ g : (I → ℝ) → ℝ, ∀ t, Two (observation w (u t)) (fun x => (g x-v t)^2) E r

/-- With probability t both inputs prepare the same observation.
Otherwise each uses its own zero-cost state. -/
theorem share_lower {T : Type*} {u : T → I → ℝ} {v : T → ℝ}
    (hs : succeeds w u v E r) (s p : T) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : t*omega w (u s) (u p) ≤ E) :
    t*((v s-v p)/2)^2 ≤ r := by
  obtain ⟨g,h⟩ := hs
  let x (i : I) := (u s i+u p i)/2
  have hm := cost_midpoint w (u s) (u p)
  have h1 := h s (u s) x t ht (by rw [cost_zero,hm.1,mul_zero,zero_add]; exact hc)
  have h2 := h p (u p) x t ht (by rw [cost_zero,hm.2,mul_zero,zero_add]; exact hc)
  have hp := sub_nonneg.mpr ht.2
  linarith only [h1,h2,mul_nonneg hp (sq_nonneg (g (u s)-v s)),
    mul_nonneg hp (sq_nonneg (g (u p)-v p)),mul_nonneg ht.1 (sq_nonneg (2*g x-v s-v p))]

/-- For E below the deterministic intersection price, the error
is still strictly positive whenever the two labels differ. -/
theorem binary (hw : ∀ i, 0 ≤ w i) (v : Bool → ℝ) (u : Bool → I → ℝ)
    (hE : 0 < E) (hc : E ≤ omega w (u false) (u true)) :
    succeeds w u v E r ↔
      (E/omega w (u false) (u true))*((v false-v true)/2)^2 ≤ r := by
  let P := omega w (u false) (u true)
  let D := ((v false-v true)/2)^2
  let b := D/P
  have hp : 0 < P := hE.trans_le hc
  have hd : 0 ≤ D := sq_nonneg _
  have hb : 0 ≤ b := div_nonneg hd hp.le
  constructor
  · intro hs
    exact share_lower hs false true ⟨div_nonneg hE.le hp.le,(div_le_one hp).mpr hc⟩
      (div_mul_cancel₀ E hp.ne').le
  intro h
  have hr : b*E ≤ r := by
    change E/P*D ≤ r at h
    exact le_trans (le_of_eq (show b*E=E/P*D by unfold b; ring)) h
  have hgap (s t : Bool) : ((v s-v t)/2)^2 ≤ b*omega w (u s) (u t) := by
    have h0 (s : Bool) : 0 ≤ b*omega w (u s) (u s) := mul_nonneg hb (omega_nonneg hw _ _)
    have he : D = b*P := (div_mul_cancel₀ D hp.ne').symm
    cases s <;> cases t
    · simpa using h0 false
    · exact he.le
    · rw [omega_comm,← neg_sub (v false) (v true),neg_div,neg_sq]
      exact he.le
    · simpa using h0 true
  have hh := support hw v u hb hr (fun s t => by linarith only [hr,hgap s t])
  exact ⟨_,fun t => (hh.bounds (fun i => cost_nonneg hw (u i)) t).two⟩

end ModularTime.Gowdy.Shared
