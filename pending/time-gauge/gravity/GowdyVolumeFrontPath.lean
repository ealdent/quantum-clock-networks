import GowdyVolumeFrontTrace

/-! # Propagation under a time-dependent quadratic lower bound -/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {a b t c s D R : ℝ}

variable {r : ℝ}

omit [CompleteSpace E] in
theorem reciprocal (h : Endpoint s r) (hx : OnInterval s x) :
    ∃ z : Kin E, TimesK z x ∧ OnInterval s z := by
  rcases h with ⟨hs,_⟩|⟨hs,_⟩
  · obtain ⟨z,hz,hb,_⟩ := hx.divide hs
    exact ⟨z,hz,hb⟩
  · obtain ⟨z,hz,hb,_⟩ := hx.divide_neg hs
    exact ⟨z,hz,hb⟩

theorem current_lower {C : E →L[ℂ] E}
    (h : Endpoint s r) (hx : OnInterval s x) (hz : OnInterval s z) (he : TimesK z x)
    (hD : 0 ≤ D) (hc : ∀ y : E, D * r^2 * ‖y‖^2 ≤ (⟪y,C y⟫_ℂ).re) (c : ℝ) :
    (3/4 + D) * ‖T (|s|+1) c x‖^2 - current C (|s|+1) c x z ≤
      D * (deficit |r| * ‖x‖^2) := by
  unfold current
  linarith only [hc (T (|s|+1) c z),
    mul_le_mul_of_nonneg_left (local_deficit h hx hz he c) hD]

private theorem path_estimate {F q v H : ℝ → ℝ} {K : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (H t) t)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (3/4 + v t) t)
    (hle : ∀ t ∈ Icc a b, H t ≤ v t * K) :
    F b ≤ F a + (q b - q a - 3/4*(b-a)) * K := by
  let f (t : ℝ) := F t - (q t - 3/4*t)*K
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt f (H t - v t * K) t := by
    have h := (hF t ht).sub (((hq t ht).sub ((hasDerivAt_id' t).const_mul (3/4))).mul_const K)
    exact h.congr_deriv (by ring)
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.le.trans
        (sub_nonpos.mpr (hle t (interior_subset ht))))
  have h := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at h
  linarith only [h]

variable (A : Model E)

theorem path (hab : a ≤ b) (h : Endpoint s r) (hx : OnInterval s x)
    {q v : ℝ → ℝ} (hq : ∀ t ∈ Icc a b, HasDerivAt q (3/4 + v t) t)
    (hv : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hc : ∀ t ∈ Icc a b, ∀ y : E, v t * r^2 * ‖y‖^2 ≤ (⟪y,A.C t y⟫_ℂ).re) :
    below A x b (q b) ≤ below A x a (q a) +
      (q b - q a - 3/4*(b-a)) * (deficit |r| * ‖x‖^2) := by
  obtain ⟨z,hz,hb⟩ := reciprocal h hx
  let H (t : ℝ) := (3/4 + v t) * ‖T (|s|+1) (q t) ((history A).U 0 t x)‖^2 -
    VolumeCurrent.flux A (|s|+1) x z 0 t (q t)
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt (fun t => below A x t (q t)) (H t) t :=
    moving A (hq t ht) (by positivity : 0 ≤ |s|+1) hz hx.band hb.band
  refine path_estimate (F := fun t => below A x t (q t)) (H := H) (q := q) (v := v)
    (K := deficit |r| * ‖x‖^2) hab hd hq fun t ht => ?_
  have hu := current_lower h (hx.evolve A 0 t) (hb.evolve A 0 t) (preserved A 0 t hz)
    (hv t ht) (hc t ht) (q t)
  rw [LinearIsometryEquiv.norm_map ((history A).U 0 t) x] at hu
  unfold H VolumeCurrent.flux
  exact hu


#print axioms reciprocal
#print axioms current_lower
#print axioms path
end ADM.Gowdy.VolumeFront
