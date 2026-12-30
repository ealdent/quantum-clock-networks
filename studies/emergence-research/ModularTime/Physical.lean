import ModularTime.Stationary

/-! Unconditional mixed-state capacity through one bit. The diagonal
mean form uses a simultaneous energy and mean eigenbasis. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}
open Filter Topology ClockStationary PathQubit
variable [NeZero d] (R : Orbit C) (μ : Measure Interval) [IsProbabilityMeasure μ]
variable {T : Type} [Fintype T] {A : Dates T} {r k B : ℝ}

theorem length_nonneg (b : R.path.budget L) : 0 ≤ L := by
  simpa using PathClock.lower R.path R.step (fun x y => R.elapsed x.val y.val) b 0

theorem reduced (h : R.avg μ = D C.p) (b : R.path.budget L) (n : ℕ) :
    ∃ (V : Frame (Fin d)) (y : Fin d → ℝ),
    R.path.information μ = (experiment R V).information ∧
      (experiment R V).risk (levels C) y ≤ ((L + drift C (amp R) n)/π)^2 := by
  obtain ⟨V,y,m⟩ := approximate R (out R) b n
  refine ⟨V,fun i => y i/π,equal_information R μ h V,?_⟩
  rw [risk]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right m pi_pos.le) _

theorem limit (h : R.avg μ = D C.p) (b : R.path.budget L)
    (g : Mixed.Gap A (levels C) (mark R) r) (hk : 2 ≤ k) (m : Mixed.Majorant k B) :
    let δ := r/1000*kernel (k-2) 1
    0 < B-δ ∧ R.path.information μ ≤ k*(L/π)^2 + log (B-δ) := by
  intro δ
  have hp : 0 < B-δ := (Mixed.Experiment.partition (A := experiment R 1) g
    (fun _ => 0) hk m).2
  refine ⟨hp,?_⟩
  have t := (((((decay C (amp R)).const_add L).div_const π).pow 2).const_mul k).add_const
    (log (B-δ))
  rw [add_zero] at t
  apply ge_of_tendsto t
  filter_upwards with n
  obtain ⟨V,y,u,q⟩ := reduced R μ h b n
  have l := (Mixed.Experiment.partition (A := experiment R V) g y hk m).1
  exact u.le.trans (l.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ k)) _))

theorem all (h : R.avg μ = D C.p) (b : R.path.budget L) :
    R.path.information μ ≤ log 2 - 1/2 + 2*(L/π)^2 := by
  obtain ⟨n,A,u⟩ := date_zeros R μ h
  obtain ⟨r,g⟩ := u.gap
  have m : Mixed.Majorant 2 peak := fun _ _ z => ClockStationary.split z
  obtain ⟨p,l⟩ := limit R μ h b g le_rfl m
  have a := log_le_log p (sub_le_self _ (mul_nonneg (by linarith [g.lo])
    (Mixed.gpos _ _).le))
  unfold peak at l a
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at a
  linarith only [a,l]

theorem short {s : ℝ} (h : R.avg μ = D C.p) (b : R.path.budget L)
    (hs : 0 < s) (hi : s ≤ 1) (budget : Clock.width L ≤ s) :
    R.path.information μ ≤ ent s ∧
      (R.path.information μ = ent s → μ = balanced) := by
  obtain ⟨n,A,u⟩ := date_zeros R μ h
  obtain ⟨r,g,w⟩ := u.minimum
  obtain ⟨β,hβ,m⟩ := Mixed.Experiment.tangent hs hi
  obtain ⟨p,l⟩ := limit R μ h b g hβ m
  have v : β * (L/π)^2 ≤ β*s/4 := by
    unfold Clock.width at budget
    linarith only [mul_le_mul_of_nonneg_left budget (by linarith : 0 ≤ β)]
  have a := log_le_log p (sub_le_self _ (mul_nonneg (by linarith [g.lo])
    (Mixed.gpos _ _).le))
  rw [log_exp] at a
  refine ⟨by linarith only [a,v,l],fun eq => ?_⟩
  have z : r = 0 := by
    by_contra ne
    have f := log_lt_log p (sub_lt_self _ (mul_pos (div_pos
      (lt_of_le_of_ne g.lo (Ne.symm ne)) (by norm_num)) (Mixed.gpos _ _)))
    rw [log_exp] at f
    linarith only [v,f,eq,l]
  obtain ⟨i,j,ne,a,pair⟩ := w (by linarith)
  rw [z,add_zero] at pair
  exact endpoint R μ h ne a pair

theorem bound (h : R.avg μ = D C.p) (b : R.path.budget L) (hi : L ≤ π/2) :
    R.path.information μ ≤ Clock.ceiling L := by
  have v := Clock.width_in (length_nonneg R b) hi
  rcases v.1.eq_or_lt with z|p
  · unfold Clock.ceiling
    rw [← z]
    apply ge_of_tendsto (ent_cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hu
    have u : 0 < t := ht
    exact (short R μ h b u (le_of_lt hu) (z.ge.trans u.le)).1
  exact (short R μ h b p v.2 le_rfl).1

theorem rigid (h : R.avg μ = D C.p) (b : R.path.budget L)
    (lo : 0 < L) (hi : L ≤ π/2) (e : R.path.information μ = Clock.ceiling L) :
    μ = balanced ∧ ∀ l, R.path.budget l → L ≤ l := by
  have v : 0 < Clock.width L := by unfold Clock.width; positivity
  refine ⟨(short R μ h b v (Clock.width_in lo.le hi).2 le_rfl).2 e,fun l a => ?_⟩
  by_contra! ne
  exact (Clock.increasing (length_nonneg R a) hi ne).not_ge
    (e.ge.trans (bound R μ h a (ne.le.trans hi)))

end
end ModularTime.Physical
