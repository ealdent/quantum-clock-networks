import GravInsertionProfile

/-! # Divergence of each even directional derivative packet

Only m+1 fixed representatives are needed to test derivative order 2m.
-/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480
open HalfFock (d B)
open HalfFock.Variance (poly)
open HalfFock.Moments (probeAt poly_probe pairings pairings_ne)
open HalfFock.Insertion (jetRow jet_identity jet_zero)
open TorusSpace
open HalfFock.Dilation (factor)

theorem zoom_detects {s : ℝ} (hs : s ≠ 0) {m : ℕ} (hm : 0 < m) (A : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      b^(2*m-1) * A < ‖zoom m b (signal m (rows (evolved s)))‖ := by
  by_contra! h
  let β : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have bpos (n : ℕ) : 0 < β n := by unfold β; positivity
  have bzero : Tendsto β atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := signal m (rows (evolved s))
  have small : Tendsto (fun n => zoom m (β n) v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => h _ (bpos n))
    simpa only [zero_pow (by omega : 2*m-1 ≠ 0),zero_mul] using
      ((bzero.pow (2*m-1)).mul_const A)
  obtain ⟨a,ha,ea⟩ := (tendstoInMeasure_of_tendsto_Lp small).exists_seq_tendsto_ae
  have ev : ∀ᵐ t ∂μ, ∀ n : ℕ, zoom m (β n) v t = profile s m t (β n) • WJ 1 :=
    ae_all_iff.mpr fun n => zoom_evolved s m (bpos n)
  obtain ⟨t,ht,hq,hv,hz⟩ := (law_pos.and (ea.and
      (ev.and (Lp.coeFn_zero Weighted 2 μ)))).exists
  have hlim : Tendsto (fun n => zoom m (β (a n)) v t) atTop (𝓝 (profile s m t 0 • WJ 1)) :=
    (((profile_cont s m t).continuousAt.tendsto.comp (bzero.comp ha.tendsto_atTop)).smul
      (tendsto_const_nhds (x:=WJ 1))).congr (fun n => (hv (a n)).symm)
  exact profile_nonzero hs m ht 0
    ((tendsto_nhds_unique hlim hq).trans hz)

variable {ι : Type*} {l : Filter ι} {u : Interaction} {r : Critical u} {c : ι → Test u}
  {f : R} {s : ℝ} {m : ℕ}

/-- A single weakly convergent difference response suffices. -/
theorem signal_price (hs : s ≠ 0) (hm : 0 < m) (hf : B f f = 1)
    (h : Weak l (fun i => signal m (responses u r f (c i)))
      (signal m (rows (evolved s)))) :
    Tendsto (fun i => ‖derivativePacket u r f (2*m) (c i)‖) l atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  obtain ⟨b,hb,he⟩ := zoom_detects hs hm A
  by_contra hA
  have freq : ∃ᶠ i in l, ‖derivativePacket u r f (2*m) (c i)‖ ≤ A :=
    (not_eventually.mp hA).mono fun _ e => le_of_not_ge e
  have upper : ‖zoom m b (signal m (rows (evolved s)))‖^2 ≤ (b^(2*m-1) * A)^2 := by
    apply (h.act (zoom m b)).bound
    refine freq.mono fun i hi => ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((zoom_norm hb hm (signal_ae u r f m hf (c i))).trans
        (mul_le_mul_of_nonneg_left hi (by positivity))) 2
  obtain ⟨i,hi⟩ := freq.exists
  have hA' := (norm_nonneg _).trans hi
  exact (pow_lt_pow_left₀ he (by positivity) (by decide : 2 ≠ 0)).not_ge upper

/-- It suffices that the m+1 probe moments for orders 0,2,...,2m have the
prescribed weak limits. -/
theorem finite_jet_price (hs : s ≠ 0) (hm : 0 < m) (hf : B f f = 1)
    (h : ∀ k ≤ m, Weak l (fun i => responses u r f (c i) k) (rows (evolved s) k)) :
    Tendsto (fun i => ‖derivativePacket u r f (2*m) (c i)‖) l atTop := by
  have H (n k : ℕ) (hn : k+n ≤ m) :
      Weak l (fun i => masked n (responses u r f (c i)) k) (masked n (rows (evolved s)) k) := by
    induction n generalizing k with
    | zero => exact h k hn
    | succ n ih =>
      exact ((ih (k+1) (by omega)).act (suppress X).act).sub
        ((ih k (by omega)).act (attenuate X).act)
  exact signal_price hs hm hf ((H m 0 (by omega)).scale _)

/-- Every positive even order and every fixed unit direction diverge, in
the norm of the physical packet after differentiation. -/
theorem Incoming.dilation_derivative (h : Incoming u r l c (fun p => Rate.evolve s (J p)))
    (hs : s ≠ 0) (hm : 0 < m) (hf : B f f = 1) :
    Tendsto (fun i => ‖derivativePacket u r f (2*m) (c i)‖) l atTop :=
  signal_price hs hm hf (h.signal_weak hf m)

#print axioms zoom_detects
#print axioms signal_price
#print axioms finite_jet_price
#print axioms Incoming.dilation_derivative
end ADM.Quantum.GravJoint.Local
