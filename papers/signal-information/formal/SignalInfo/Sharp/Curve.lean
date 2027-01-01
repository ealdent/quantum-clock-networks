import SignalInfo.Extension.CompleteOpt

/-! The one-large-eigenvalue entropy curve, including both endpoints. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo SignalLab Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] {a b : ℝ}

/-- Each of the other n−1 probabilities. -/
def rest (n : ℕ) (a : ℝ) := (1-a) / ((n:ℝ)-1)

def h (n : ℕ) (a : ℝ) :=
  -(a * Real.log a + ((n:ℝ)-1) * (rest n a * Real.log (rest n a)))

def overlapAt (n : ℕ) (a : ℝ) := ((n:ℝ)*a-1) / ((n:ℝ)-1)

omit [NeZero n] in
theorem size (hn : 2 ≤ n) : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)

theorem curveContinuous (n : ℕ) : Continuous (h n) := by
  have c : Continuous (rest n) := by unfold rest; fun_prop
  exact (Real.continuous_mul_log.add
    (continuous_const.mul (Real.continuous_mul_log.comp c))).neg

theorem leftLt (hn : 2 ≤ n) : 1/(n:ℝ) < 1 :=
  (div_lt_iff₀ cardPos).mpr (by simpa using size hn)

theorem curveLeft (hn : 2 ≤ n) : h n (1 / n) = Real.log n := by
  have z := (sub_pos.mpr (size hn)).ne'
  have e : rest n (1/n) = 1/n := by
    unfold rest
    field_simp [cardPos.ne',z]
  rw [h,e,Real.log_div one_ne_zero cardPos.ne',Real.log_one]
  field_simp [cardPos.ne']
  ring

theorem curveRight (n : ℕ) : h n 1 = 0 := by simp [h,rest]

theorem curveStrict (hn : 2 ≤ n) : StrictAntiOn (h n) (Set.Icc (1 / n) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (curveContinuous n).continuousOn
  rw [interior_Icc]
  intro x hx
  have m := sub_pos.mpr (size hn)
  have l := (div_lt_iff₀ cardPos).mp hx.1
  have p := (div_pos one_pos cardPos).trans hx.1
  have r : 0 < rest n x := div_pos (sub_pos.mpr hx.2) m
  have k : rest n x < x := (div_lt_iff₀ m).mpr (by linarith)
  have d := ((hasDerivAt_id' x).const_sub (1:ℝ)).div_const ((n:ℝ)-1)
  have u := (Real.hasDerivAt_mul_log r.ne').comp x d
  have v := ((Real.hasDerivAt_mul_log p.ne').add (u.const_mul ((n:ℝ)-1))).neg
  rw [show deriv (h n) x = _ from v.deriv]
  have e : ((n:ℝ)-1) * ((Real.log (rest n x) + 1) * (-1 / ((n:ℝ)-1))) =
      -(Real.log (rest n x) + 1) := by field_simp
  linarith [Real.log_lt_log r k]

theorem curveInverse (hn : 2 ≤ n) {S : ℝ} (lo : 0 ≤ S) (hi : S ≤ Real.log n) :
    ∃! x, x ∈ Set.Icc (1/(n:ℝ)) 1 ∧ h n x = S := by
  obtain ⟨x,u,e⟩ := intermediate_value_Icc' (leftLt hn).le (curveContinuous n).continuousOn
    (show S ∈ Set.Icc (h n 1) (h n (1/n)) by rw [curveLeft hn,curveRight]; exact ⟨lo,hi⟩)
  exact ⟨x,⟨u,e⟩,fun y v => (curveStrict hn).injOn v.1 u (v.2.trans e.symm)⟩

theorem overlapRange (hn : 2 ≤ n) (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) :
    overlapAt n a ∈ Set.Icc (0:ℝ) 1 := by
  have m := sub_pos.mpr (size hn)
  refine ⟨div_nonneg (sub_nonneg.mpr ?_) m.le, (div_le_iff₀ m).mpr ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ cardPos).mp ha.1
  · nlinarith [ha.2, (cardPos (n:=n))]

theorem completeClosed (hb : b ∈ Set.Icc (0:ℝ) 1) :
    completeGram n b ∈ Feasible (uniform n) 0 ∧ (∀ i j, 0 ≤ completeGram n b i j) := by
  have nn (i j : Fin n) : 0 ≤ completeGram n b i j := by
    rw [completeEntries]
    split
    · exact (uniformPos _).le
    exact div_nonneg hb.1 cardPos.le
  exact ⟨⟨(Matrix.PosSemidef.one.smul (div_nonneg (sub_nonneg.mpr hb.2) cardPos.le)).add
    (flatPSD.smul hb.1), fun i => by rw [completeEntries,if_pos rfl],
    fun i j _ => by simpa using nn i j⟩,nn⟩

/-- The entropy identity for the complete graph extends to the rank-one endpoint. -/
theorem completeCurve (hn : 2 ≤ n) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    seriesEntropy (completeGram n b) = h n ((1+((n:ℝ)-1)*b)/n) := by
  have c : Continuous (completeGram n) := by unfold completeGram; fun_prop
  have left : ContinuousOn (fun t => seriesEntropy (completeGram n t)) (Set.Icc 0 1) :=
    (seriesEntropy_continuousOn (c:=0) uniformSum).comp c.continuousOn
      (fun _ ht => (completeClosed ht).1)
  have right : Continuous (fun t => h n ((1+((n:ℝ)-1)*t)/n)) :=
    (curveContinuous n).comp (by fun_prop)
  have closed := isClosed_Icc.isClosed_eq left right.continuousOn
  suffices Set.Ioo 0 1 ⊆ {t ∈ Set.Icc 0 1 | seriesEntropy (completeGram n t) =
      h n ((1+((n:ℝ)-1)*t)/n)} by
    exact (closure_minimal this closed (by rw [closure_Ioo zero_ne_one]; exact hb)).2
  intro t ht
  refine ⟨⟨ht.1.le,ht.2.le⟩,?_⟩
  have m := sub_pos.mpr (size hn)
  have e : (1+((n:ℝ)-1)*t)/n = (1-t)/n+t := by field_simp [cardPos.ne']; ring
  have r : rest n ((1+((n:ℝ)-1)*t)/n) = (1-t)/n := by
    unfold rest
    field_simp [cardPos.ne']
    ring
  rw [completeEntropy ht.1 ht.2,h,r,e]

end SignalRead.Sharp
