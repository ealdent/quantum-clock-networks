import Even
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- How long it takes. The order of the occasions fixes which event can influence which, but it does not say how much time passes. A field with a mass is a clock itself: a wave of it that is at rest and even in space swings at a rate that is given by the mass. Take two accounts of the same bare questions by spacetimes with the light of flat space, or of any space in one piece in which every place has places at all small distances around it (`far`). In both of them the field has the same value on every occasion at every place. The lengths of time may grow or shrink from event to event, by the factors `a` and `a'`, and the masses `M` and `M'` may differ. It is shown that the two accounts have the same times, up to one common shift (`shift`), and that a clock at rest that is driven by the mass ticks equally often between any two occasions in both accounts (`ticks`). -/
namespace Tally
open Set Filter Topology MeasureTheory

variable {X : Type*} [MetricSpace X] [ProperSpace X] {R K : Type*} {I I' : Set ℝ} {o o' : ℝ} {T : R → Even.Cut I o X} {T' : R → Even.Cut I' o' X} {see see₂ : K → ℝ × X → ℝ}

/-- **Two accounts of the same field.** On every occasion `r` the field has the same value at every place in both accounts. At every place the waves tell any two times from each other. The occasions follow each other in the same way. Both accounts have enough moments, and in the first one, there are at every place two occasions one after the other for any two times. -/
structure Both (see : K → ℝ × X → ℝ) (see₂ : K → ℝ × X → ℝ) (T : R → Even.Cut I o X) (T' : R → Even.Cut I' o' X) : Prop where
  same : ∀ h r x, see h ((T r).1 x, x) = see₂ h ((T' r).1 x, x)
  tells : ∀ x, ∀ t ∈ I, ∀ s ∈ I, (∀ h, see h (t, x) = see h (s, x)) → t = s
  tells' : ∀ x, ∀ t ∈ I', ∀ s ∈ I', (∀ h, see₂ h (t, x) = see₂ h (s, x)) → t = s
  order : ∀ r s, (∀ x, (T r).1 x ≤ (T s).1 x) ↔ ∀ x, (T' r).1 x ≤ (T' s).1 x
  fine : Even.Fine T
  fine' : Even.Fine T'
  two : ∀ x, ∀ t ∈ I, ∀ s ∈ I, t ≤ s → ∃ r u, (T r).1 x = t ∧ (T u).1 x = s ∧ ∀ y, (T r).1 y ≤ (T u).1 y

/-- If light does not get from one event to another one, some moment has the one event before it and the other one after it. -/
theorem between (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (f : Even.Fine T) {x y : X} {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (h : t - s < dist x y) : ∃ r, t ≤ (T r).1 x ∧ (T r).1 y ≤ s := by
  obtain ⟨U, h₁, h₂⟩ := Even.part oI cI ho (⟨(t, x), ht⟩ : Even.Event I X) ⟨(s, y), hs⟩ (by
    show ¬dist y x ≤ t - s
    rw [dist_comm]; exact not_le.mpr h)
  have h₁ : t < U.1 x := h₁
  have h₂ : U.1 y < s := h₂
  obtain ⟨r, hr⟩ := f.above U (s - U.1 y) (by linarith)
  exact ⟨r, h₁.le.trans (hr x).1, by linarith [(hr y).2]⟩

omit [ProperSpace X] in
theorem steep (U : Even.Cut I o X) {x y : X} (h : x ≠ y) : U.1 x - U.1 y < dist x y := by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := U.2
  have := sl x y
  have p := dist_pos.mpr h
  nlinarith

/-- **The two accounts have the same times, up to one common shift.** -/
theorem shift [PreconnectedSpace X] [Nonempty X] (far : ∃ ρ > 0, ∀ (x : X) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') (b : Both see see₂ T T') : ∃ τ, ∀ r x, (T' r).1 x = (T r).1 x + τ := by
  classical
  have ex : ∀ x, ∀ t ∈ I, ∃ r, (T r).1 x = t := fun x t ht => by
    obtain ⟨r, -, h, -⟩ := b.two x t ht t ht le_rfl
    exact ⟨r, h⟩
  -- The time in the second account is a function of the time in the first one, at every place.
  let G : X → ℝ → ℝ := fun x t => if h : t ∈ I then (T' (ex x t h).choose).1 x else 0
  have val : ∀ r x, (T' r).1 x = G x ((T r).1 x) := fun r x => by
    have h : (T r).1 x ∈ I := (T r).2.1 x
    show _ = dite _ _ _
    rw [dif_pos h]
    refine b.tells' x _ ((T' r).2.1 x) _ ((T' _).2.1 x) fun k => ?_
    rw [← b.same, ← b.same, (ex x _ h).choose_spec]
  have inj : ∀ x, ∀ t ∈ I, ∀ s ∈ I, G x t = G x s → t = s := fun x t ht s hs e => by
    obtain ⟨r, rfl⟩ := ex x t ht
    obtain ⟨u, rfl⟩ := ex x s hs
    refine b.tells x _ ht _ hs fun k => ?_
    rw [b.same, b.same, val, val, e]
  have mono : ∀ x, ∀ t ∈ I, ∀ s ∈ I, t < s → G x t < G x s := fun x t ht s hs l => by
    obtain ⟨r, u, h₁, h₂, h⟩ := b.two x t ht s hs l.le
    have := (b.order r u).mp h x
    rw [val, val, h₁, h₂] at this
    exact lt_of_le_of_ne this fun e => l.ne (inj x t ht s hs e)
  have le : ∀ x, ∀ t ∈ I, ∀ s ∈ I, (t ≤ s ↔ G x t ≤ G x s) := fun x t ht s hs => by
    constructor
    · intro l
      rcases l.eq_or_lt with rfl | l
      exacts [le_rfl, (mono x t ht s hs l).le]
    · intro l
      by_contra no
      exact absurd (mono x s hs t ht (not_le.mp no)) (not_lt.mpr l)
  have mem' : ∀ x, ∀ t ∈ I, G x t ∈ I' := fun x t ht => by
    obtain ⟨r, rfl⟩ := ex x t ht
    rw [← val]; exact (T' r).2.1 x
  -- Light has the same reach in both accounts.
  have fwd : ∀ x y, x ≠ y → ∀ t ∈ I, ∀ s ∈ I, t - s < dist x y → G x t - G y s < dist x y := fun x y n t ht s hs h => by
    obtain ⟨r, h₁, h₂⟩ := between oI cI ho b.fine ht hs h
    have h₃ := (le x _ ht _ ((T r).2.1 x)).mp h₁
    have h₄ := (le y _ ((T r).2.1 y) _ hs).mp h₂
    rw [← val] at h₃ h₄
    linarith [steep (T' r) n]
  have back : ∀ x y, x ≠ y → ∀ t ∈ I, ∀ s ∈ I, G x t - G y s < dist x y → t - s < dist x y := fun x y n t ht s hs h => by
    obtain ⟨r, h₁, h₂⟩ := between oI' cI' ho' b.fine' (mem' x t ht) (mem' y s hs) h
    rw [val] at h₁ h₂
    have h₃ := (le x _ ht _ ((T r).2.1 x)).mpr h₁
    have h₄ := (le y _ ((T r).2.1 y) _ hs).mpr h₂
    linarith [steep (T r) n]
  obtain ⟨ρ, ρ0, far⟩ := far
  have at_dist : ∀ x : X, ∀ d > 0, d < ρ → ∃ y, x ≠ y ∧ dist x y = d := fun x d hd dρ => by
    obtain ⟨y, this⟩ := far x d hd dρ
    exact ⟨y, fun e => by rw [← e, dist_self] at this; linarith, this⟩
  -- A long stretch of time is made of short ones.
  have chain : ∀ F : ℝ → ℝ, (∀ s ∈ I, ∀ t ∈ I, s ≤ t → t - s < ρ → F t ≤ F s) → ∀ s ∈ I, ∀ t ∈ I, s ≤ t → F t ≤ F s := fun F loc => by
    have step : ∀ n : ℕ, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → t - s < (n + 1 : ℕ) * (ρ / 2) → F t ≤ F s := fun n => by
      induction n with
      | zero => exact fun s hs t ht l h => loc s hs t ht l (by push_cast at h; linarith)
      | succ n ih =>
        intro s hs t ht l h
        by_cases q : t - s < ρ
        · exact loc s hs t ht l q
        push_neg at q
        have mI : t - ρ / 2 ∈ I := cI.out hs ht ⟨by linarith, by linarith⟩
        exact (loc _ mI t ht (by linarith) (by linarith)).trans (ih s hs _ mI (by linarith) (by push_cast at h ⊢; linarith))
    intro s hs t ht l
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / (ρ / 2))
    rw [div_lt_iff₀ (by linarith)] at hn
    exact step n s hs t ht l (hn.trans_le (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by linarith)))
  -- No stretch of time gets longer.
  have short : ∀ x, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → G x t - G x s ≤ t - s := fun x s₀ hs₀ t₀ ht₀ l₀ => by
    suffices G x t₀ - t₀ ≤ G x s₀ - s₀ by linarith
    refine chain (fun t => G x t - t) (fun s hs t ht l small => ?_) s₀ hs₀ t₀ ht₀ l₀
    suffices G x t - G x s ≤ t - s by show G x t - t ≤ G x s - s; linarith
    refine le_of_forall_pos_le_add fun ε' ε0' => ?_
    have ε0 : 0 < min ε' ρ := lt_min ε0' ρ0
    refine le_trans ?_ (add_le_add_left (min_le_left ε' ρ) _)
    have ερ := min_le_right ε' ρ
    generalize min ε' ρ = ε at ε0 ερ ⊢
    obtain ⟨y, n, hy⟩ := at_dist x ((t - s) / 2 + ε / 2) (by linarith) (by linarith)
    have mI : (s + t) / 2 ∈ I := cI.out hs ht ⟨by linarith, by linarith⟩
    have h₁ := fwd x y n t ht _ mI (by rw [hy]; linarith)
    have h₂ := fwd y x n.symm _ mI s hs (by rw [dist_comm, hy]; linarith)
    rw [dist_comm] at h₂
    linarith
  have con : ∀ x, ContinuousOn (G x) I := fun x => by
    refine Metric.continuousOn_iff.mpr fun t ht ε ε0 => ⟨ε, ε0, fun s hs h => ?_⟩
    rw [Real.dist_eq] at *
    rw [abs_lt] at *
    rcases le_total s t with l | l
    · have h₁ := short x s hs t ht l
      have h₂ := (le x s hs t ht).mp l
      constructor <;> linarith
    · have h₁ := short x t ht s hs l
      have h₂ := (le x t ht s hs).mp l
      constructor <;> linarith
  -- No stretch of time gets shorter.
  have long : ∀ x, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → t - s ≤ G x t - G x s := fun x s₀ hs₀ t₀ ht₀ l₀ => by
    suffices t₀ - G x t₀ ≤ s₀ - G x s₀ by linarith
    refine chain (fun t => t - G x t) (fun s hs t ht l small => ?_) s₀ hs₀ t₀ ht₀ l₀
    suffices t - s ≤ G x t - G x s by show t - G x t ≤ s - G x s; linarith
    by_contra no
    push_neg at no
    have g0 := (le x s hs t ht).mp l
    obtain ⟨y, n, hy⟩ := at_dist x (((t - s) + (G x t - G x s)) / 4) (by linarith) (by linarith)
    have h₁ := fwd y x n.symm s hs s hs (by rw [sub_self]; exact dist_pos.mpr n.symm)
    have h₂ := fwd x y n t ht t ht (by rw [sub_self]; exact dist_pos.mpr n)
    rw [dist_comm] at h₁
    obtain ⟨u, uI, h₃, h₄⟩ : ∃ u ∈ I, G x t - G y u < dist x y ∧ G y u - G x s < dist x y := by
      by_cases q : G x t - G y s < dist x y
      · exact ⟨s, hs, q, h₁⟩
      push_neg at q
      have sub : Icc s t ⊆ I := cI.out hs ht
      obtain ⟨v, hv₁, hv₂⟩ := exists_between (show G x t - dist x y < min (G x s + dist x y) (G y t) from lt_min (by linarith) (by linarith))
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc l ((con y).mono sub) ⟨by linarith, (hv₂.trans_le (min_le_right _ _)).le⟩
      exact ⟨u, sub hu, by linarith, by linarith [min_le_left (G x s + dist x y) (G y t)]⟩
    have h₅ := back x y n t ht u uI h₃
    have h₆ := back y x n.symm u uI s hs (by rwa [dist_comm])
    rw [dist_comm] at h₆
    linarith
  have move : ∀ x, ∀ t ∈ I, G x t = t + (G x o - o) := fun x t ht => by
    rcases le_total o t with l | l
    · linarith [short x o ho t ht l, long x o ho t ht l]
    · linarith [short x t ht o ho l, long x t ht o ho l]
  -- The shift is the same at places near each other, so it is the same at all places.
  obtain ⟨ζ, ζ0, hζ⟩ := Metric.isOpen_iff.mp oI o ho
  have near : ∀ x y, dist x y < ζ → G x o - o ≤ G y o - o := fun x y h => by
    by_cases n : x = y
    · rw [n]
    have p := dist_pos.mpr n
    refine le_of_forall_pos_le_add fun ε ε0 => ?_
    have mI : o + (dist x y - min ε (dist x y)) ∈ I := hζ (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      linarith [lt_min ε0 p])
    have := fwd x y n _ mI o ho (by linarith [lt_min ε0 p])
    rw [move x _ mI, move y o ho] at this
    linarith [min_le_left ε (dist x y)]
  have loc : IsLocallyConstant fun x => G x o - o := (IsLocallyConstant.iff_eventually_eq _).mpr fun x => by
    filter_upwards [Metric.ball_mem_nhds x ζ0] with y hy
    exact le_antisymm (near y x hy) (near x y (by rw [dist_comm]; exact hy))
  let z : X := Classical.arbitrary X
  refine ⟨G z o - o, fun r x => ?_⟩
  rw [val, move x _ ((T r).2.1 x), loc.apply_eq_of_preconnectedSpace x z]

/-- The wave has the value one near the place `x` at the time `t`, and it is at rest. -/
def Level (F : ℝ × X → ℝ) (t : ℝ) (x : X) : Prop := (∀ᶠ y in 𝓝 x, F (t, y) = 1) ∧ HasDerivAt (fun t => F (t, x)) 0 t

/-- **The mass drives a clock.** At every event a wave can start at rest and even in space, and then it begins to swing. `a (t, x)` says how much time passes there, and in this time the clock of the mass `M` ticks at the rate `M`. So the second rate of the wave is `- (M * a) ^ 2`. This is what the wave equation of a field with the mass `M` says about such a wave. -/
structure Swings (I : Set ℝ) (see : K → ℝ × X → ℝ) (M : ℝ) (a : ℝ × X → ℝ) : Prop where
  start : ∀ t ∈ I, ∀ x, ∃ h, Level (see h) t x
  swing : ∀ h, ∀ t ∈ I, ∀ x, Level (see h) t x → deriv (deriv fun t => see h (t, x)) t = -(M * a (t, x)) ^ 2
  positive : ∀ t ∈ I, ∀ x, 0 ≤ M * a (t, x)

/-- **The mass ticks equally often in both accounts**, at every event. -/
theorem rate [PreconnectedSpace X] [Nonempty X] (far : ∃ ρ > 0, ∀ (x : X) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') (b : Both see see₂ T T') {M M' : ℝ} {a a' : ℝ × X → ℝ} (w : Swings I see M a) (w' : Swings I' see₂ M' a') :
    ∃ τ, (∀ r x, (T' r).1 x = (T r).1 x + τ) ∧ ∀ t ∈ I, ∀ x, M * a (t, x) = M' * a' (t + τ, x) := by
  obtain ⟨τ, hτ⟩ := shift far oI cI ho oI' cI' ho' b
  have mem : ∀ t ∈ I, t + τ ∈ I' := fun t ht => by
    obtain ⟨r, -, h, -⟩ := b.two (Classical.arbitrary X) t ht t ht le_rfl
    rw [← h, ← hτ]; exact (T' r).2.1 _
  have eq : ∀ h, ∀ t ∈ I, ∀ x, see h (t, x) = see₂ h (t + τ, x) := fun h t ht x => by
    obtain ⟨r, -, e, -⟩ := b.two x t ht t ht le_rfl
    have := b.same h r x
    rwa [hτ, e] at this
  refine ⟨τ, hτ, fun t ht x => ?_⟩
  obtain ⟨h, lev, still⟩ := w.start t ht x
  have ev : ∀ s ∈ I, (fun t => see h (t, x)) =ᶠ[𝓝 s] fun t => see₂ h (t + τ, x) := fun s hs => by
    filter_upwards [oI.mem_nhds hs] with t ht
    exact eq h t ht x
  have lev' : Level (see₂ h) (t + τ) x := by
    refine ⟨lev.mono fun y hy => by rw [← eq h t ht y, hy], ?_⟩
    have := still.congr_of_eventuallyEq (ev t ht).symm
    have := HasDerivAt.comp_sub_const (t + τ) τ (f := fun t => see₂ h (t + τ, x)) (f' := 0) (by rwa [add_sub_cancel_right])
    simpa only [sub_add_cancel] using this
  have d : deriv (deriv fun t => see h (t, x)) t = deriv (deriv fun t => see₂ h (t, x)) (t + τ) := by
    have h₁ : deriv (fun t => see h (t, x)) =ᶠ[𝓝 t] fun s => deriv (fun t => see₂ h (t, x)) (s + τ) := by
      filter_upwards [oI.mem_nhds ht] with s hs
      rw [(ev s hs).deriv_eq]
      exact deriv_comp_add_const (fun t => see₂ h (t, x)) τ s
    rw [h₁.deriv_eq]
    exact deriv_comp_add_const (deriv fun t => see₂ h (t, x)) τ t
  rw [w.swing h t ht x ⟨lev, still⟩, w'.swing h _ (mem t ht) x lev', neg_inj] at d
  exact (pow_left_inj₀ (w.positive t ht x) (w'.positive _ (mem t ht) x) two_ne_zero).mp d

/-- **How long it takes comes out of the bare questions.** Between any two occasions `r` and `u`, a clock at rest at the place `x` that is driven by the mass ticks equally often in every account. So the length of time is fixed in units of the mass. -/
theorem ticks [PreconnectedSpace X] [Nonempty X] (far : ∃ ρ > 0, ∀ (x : X) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') (b : Both see see₂ T T') {M M' : ℝ} {a a' : ℝ × X → ℝ} (w : Swings I see M a) (w' : Swings I' see₂ M' a') (r u : R) (x : X) :
    ∫ t in (T r).1 x..(T u).1 x, M * a (t, x) = ∫ t in (T' r).1 x..(T' u).1 x, M' * a' (t, x) := by
  obtain ⟨τ, hτ, h⟩ := rate far oI cI ho oI' cI' ho' b w w'
  rw [hτ, hτ, ← intervalIntegral.integral_comp_add_right (fun t => M' * a' (t, x)) τ]
  exact intervalIntegral.integral_congr fun t ht => h t (cI.uIcc_subset ((T r).2.1 x) ((T u).2.1 x) ht) x

#print axioms shift
#print axioms rate
#print axioms ticks
end Tally
