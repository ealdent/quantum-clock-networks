import GowdyStatDetector

/-! # Uniform reliability with a nonzero detector tolerance

Outside one measurable exceptional set of true data, the same decoder
succeeds for all possible changes of bits inside the tolerance band.
The event bound uses only the law of the unperturbed measurements.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


variable {s t δ : ℝ} {K : Set ℝ} {N : ℕ} {T : Test}

private def edge (T : Test) (s t : ℝ) (n : ℕ) (a : ℝ) : Set (Data N) :=
  {ω | (T.tol:ℝ)/2 < |(bothY s t).real (above n a) - empirical n a ω|}

def Test.exceptional (T : Test) (s t : ℝ) (N : ℕ) : Set (Data N) :=
  ⋃ n ∈ T.modes, edge T s t n (1+(T.band:ℝ)) ∪ edge T s t n (1-(T.band:ℝ))

theorem Test.exceptional_measurable (T : Test) (s t : ℝ) (N : ℕ) :
    MeasurableSet (T.exceptional s t N) := by
  have hm (n : ℕ) (a : ℝ) : MeasurableSet (edge T s t n a (N := N)) :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.sub (empirical_measurable n a N)))
  exact MeasurableSet.biUnion T.modes.countable_toSet fun n _ => (hm n _).union (hm n _)

theorem Test.exceptional_bound (T : Test) (s t : ℝ) (hN : 0 < N) :
    (draws s t N).real (T.exceptional s t N) ≤
      4*T.modes.card*exp (-(N:ℝ)*(T.tol:ℝ)^2/2) := by
  have h (n : ℕ) (a : ℝ) : (draws s t N).real (edge T s t n a) ≤
      2*exp (-2*N*((T.tol:ℝ)/2)^2) :=
    event_concentration hN (above_measurable _ _) (half_pos T.tol_pos)
  unfold exceptional
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ T.modes, (2*exp (-2*N*((T.tol:ℝ)/2)^2) + 2*exp (-2*N*((T.tol:ℝ)/2)^2)) :=
      Finset.sum_le_sum fun n _ => (measureReal_union_le _ _).trans (add_le_add (h n _) (h n _))
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,
        show -2*N*((T.tol:ℝ)/2)^2 = -(N:ℝ)*(T.tol:ℝ)^2/2 by ring]
      ring

theorem Test.fits_admitted (hs : 0 < s) (ht : 0 < t) {ω ω' : Data N}
    (hω : ω ∉ T.exceptional s t N) (h : T.Admits ω ω') : T.Fits s t (T.observe ω') := by
  intro n
  have he : ω ∉ edge T s t n.val (1+(T.band:ℝ)) ∪ edge T s t n.val (1-(T.band:ℝ)) :=
    fun hm => hω (mem_iUnion₂.mpr ⟨n.val,n.property,hm⟩)
  have h₁ : |(bothY s t).real (above n.val (1+(T.band:ℝ))) -
      empirical n.val (1+(T.band:ℝ)) ω| ≤ (T.tol:ℝ)/2 :=
    not_lt.mp fun hx => he (Or.inl hx)
  have h₂ : |(bothY s t).real (above n.val (1-(T.band:ℝ))) -
      empirical n.val (1-(T.band:ℝ)) ω| ≤ (T.tol:ℝ)/2 :=
    not_lt.mp fun hx => he (Or.inr hx)
  have hb := T.band_pos
  obtain ⟨hhalf,hle⟩ := T.band_le
  rw [above_probability hs ht _ (by linarith)] at h₁ h₂
  have hv := position_pos (freq_pos n.val) hs ht
  have h₃ := tail_gap hv (a := 1) (b := 1+(T.band:ℝ)) (by norm_num) (by linarith)
  have h₄ := tail_gap hv (a := 1-(T.band:ℝ)) (b := 1) (by linarith) (by linarith)
  obtain ⟨hl,hu⟩ := h.bracket n
  unfold signal
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1],by linarith [(abs_le.mp h₁).2]⟩

theorem Test.Accurate.stable {D : T.Counts N → ℚ} (ha : T.Accurate s K δ D)
    (hs : 0 < s) (ht : 0 < t) (hK : t ∈ K) {ω ω' : Data N}
    (hω : ω ∉ T.exceptional s t N) (h : T.Admits ω ω') :
    |log t - T.answer D ω'| < δ :=
  ha t hK _ (Test.fits_admitted hs ht hω h)

/-- A fixed nonzero rational band works for arbitrary confidence budgets.
For every sufficiently large N the table uses the original nominal cuts. -/
theorem robust_reading (hs : 0 < s) (hinj : Separates s)
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) :
    ∃ T : Test, 0 < T.band ∧ ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, m ≤ N →
      ∃ D : T.Counts N → ℚ, ∀ t ∈ K, MeasurableSet (T.exceptional s t N) ∧
        (draws s t N).real (T.exceptional s t N) ≤ ρ ∧
        ∀ ω ∉ T.exceptional s t N, ∀ ω', T.Admits ω ω' → |log t - T.answer D ω'| < δ := by
  obtain ⟨T,hT⟩ := finite_test hs hinj hK hk (half_pos hd)
  refine ⟨T,by exact_mod_cast T.band_pos,fun ρ hr => ?_⟩
  let M := (4:ℝ)*T.modes.card
  let L := (T.tol:ℝ)^2/2
  have hL : 0 < L := half_pos (sq_pos_of_pos T.tol_pos)
  obtain ⟨m,hm⟩ := exists_nat_gt (log (M/ρ)/L)
  refine ⟨m+1,Nat.succ_pos _,fun N hN => ?_⟩
  obtain ⟨D,hD⟩ := hT.table hd N
  refine ⟨D,fun t ht => ⟨T.exceptional_measurable _ _ _,?_,
    fun _ hω _ ha => hD.stable hs (hk ht) ht hω ha⟩⟩
  refine (T.exceptional_bound s t (lt_of_lt_of_le (Nat.succ_pos _) hN)).trans ?_
  have hM : 0 ≤ M := by unfold M; positivity
  have hn : log (M/ρ)/L ≤ (N:ℝ) := hm.le.trans (by exact_mod_cast Nat.le_of_succ_le hN)
  rw [show -(N:ℝ)*(T.tol:ℝ)^2/2 = -(N*L) by unfold L; ring,exp_neg,← div_eq_mul_inv]
  rcases hM.eq_or_lt with h|h
  · change M / _ ≤ ρ
    rw [← h,zero_div]
    exact hr.le
  · have hc := (log_le_iff_le_exp (div_pos h hr)).mp ((div_le_iff₀ hL).mp hn)
    exact (div_le_iff₀ (exp_pos _)).mpr (((div_le_iff₀ hr).mp hc).trans_eq (mul_comm _ _))

#print axioms Test.exceptional_measurable
#print axioms Test.exceptional_bound
#print axioms Test.fits_admitted
#print axioms Test.Accurate.stable
#print axioms robust_reading
end ADM.Gowdy.UV.Stat
