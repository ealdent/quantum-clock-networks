import ModularTime.Asymptotic

/-! A strict, dimension-independent separation between the two suprema
through the full short regime, including a right neighborhood of π/2. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}
open PathCode PathQubit

theorem fast_pair (L : ℝ) :
    (fast L).source.information balanced = ent (1-cos L ^ 2) := by
  let R := (fast L).source.sample ends
  have eq : ∀ i, (R.state i).det = 0 := by
    intro i
    unfold R
    rw [Clock.samples,Matrix.det_fin_two]
    simp only [pureSignals,ray_entry]
    ring
  have h : cos (cost R) ^ 2 = cos L ^ 2 := by
    rw [length_two]
    change cos (PathMoments.turn ((fast L).source.state start)
      ((fast L).source.state finish)) ^ 2 = _
    rw [Clock.elapsed,Clock.distance,cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (norm_nonneg _)) (Clock.size _ _),Clock.pair_sum]
    simp [finish,start,fast,Fin.sum_univ_two,Real.cos_two_mul]
    ring
  refine ((fast L).source.finite_prior ends fair_pos fair_one).trans ?_
  rw [pure_equal R fair_pos fair_one eq,
    pair_value,h]
  congr 1
  ring

theorem attainable (lo : 0 < L) {d : ℕ} [NeZero d] (C : Clock d)
    (μ : Measure Interval) [IsProbabilityMeasure μ] (b : C.source.budget L) :
    C.source.information μ ≤ sender L := by
  exact le_csSup ⟨_,bounded False lo⟩ ⟨d,inferInstance,C,Orbit.pure C,μ,inferInstance,
    False.elim,by rwa [Physical.pure_path],by rw [Physical.pure_path]⟩

theorem interior (lo : 0 < L) (hi : L < π/2) :
    0 < (sin L ^ 2 - 4*(L/π)^2)/2 ∧
    (sin L ^ 2 - 4*(L/π)^2)/2 ≤ sender L - partner L := by
  have b := attainable lo (fast L) balanced
    (((fast L).length_iff _).mpr (fast_spread L lo.le).le)
  rw [fast_pair] at b
  have s : 2*(L/π) < sin L := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact Real.mul_lt_sin lo hi
  have m : 4*(L/π)^2 < sin L ^ 2 := by nlinarith [show 0 < L/π by positivity]
  refine ⟨by linarith,?_⟩
  have x : Clock.width L ≤ 1-cos L ^ 2 := by
    unfold Clock.width
    linarith [sin_sq_add_cos_sq L]
  rw [short lo hi.le,Clock.ceiling]
  have e := rise (Clock.width_in lo.le hi.le) (square_range L) x
  unfold Clock.width at *
  linarith [sin_sq_add_cos_sq L]

theorem beyond (lo : 3/2 ≤ L) :
    0.5002076 - 2*(L/π)^2 < sender L - partner L := by
  have l : 0 < L := by linarith
  have b := Dial.gain.trans_le (attainable l Dial.clock Dial.law (Dial.separation lo).1)
  have v : partner L ≤ log 2 - 1/2 + 2*(L/π)^2 := by
    obtain ⟨x,m,_⟩ := above True l
    apply csSup_le ⟨_,m⟩
    rintro _ ⟨d,p,C,R,μ,q,h,k,rfl⟩
    exact Physical.any_length R μ (h trivial) k
  linarith

theorem separated (lo : 0 < L) (hi : (L/π)^2 ≤ 0.2501038) :
    partner L < sender L := by
  rcases lt_or_ge L (π/2) with h|h
  · exact sub_pos.mp ((interior lo h).1.trans_le (interior lo h).2)
  linarith [beyond (show 3/2 ≤ L by linarith [Real.pi_gt_three])]

end
end ModularTime.Lattice
