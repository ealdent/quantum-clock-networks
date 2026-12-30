import ModularTime.Theta

/-! Compactness in the single Gibbs multiplier yields one finite
spectrum working at every multiplier. Thus even the strict lower
inequality is attained by some finite clock for every positive budget. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}

theorem finite_at (lo : 0 < L) {b : ℝ} (hb : 0 ≤ b) :
    ∃ s : Finset ℤ, exp (lead L-b*L^2) < Z s b := by
  rcases hb.eq_or_lt with e|e
  · subst b
    obtain ⟨n,h⟩ := exists_nat_gt (exp (lead L))
    let f : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
    refine ⟨(range n).map f,?_⟩
    simpa [Z,boltz] using h
  exact finite_at_positive lo e

theorem monotone {s t : Finset ℤ} (h : s ⊆ t) (b : ℝ) : Z s b ≤ Z t b :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (boltz_pos _ _).le)

theorem one_set (lo : 0 < L) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∀ b, 0 ≤ b → lead L < b*L^2+log (Z s b) := by
  let B := (|lead L|+1)/L^2
  let U (s : Finset ℤ) := {b : ℝ | exp (lead L-b*L^2) < Z s b}
  have op (s) : IsOpen (U s) := by
    unfold U Z boltz
    apply isOpen_lt <;> fun_prop
  have f {s t : Finset ℤ} (h : s ⊆ t) : U s ⊆ U t := fun b m => lt_of_lt_of_le m (monotone h b)
  have g : Set.Icc 0 B ⊆ ⋃ s, U s := by
    intro b h
    exact Set.mem_iUnion.mpr (finite_at lo h.1)
  obtain ⟨s,u⟩ := isCompact_Icc.elim_directed_cover U op g
    (fun s t => ⟨s ∪ t,f subset_union_left,f subset_union_right⟩)
  let v := insert (0:ℤ) s
  have z : 0 ∈ v := mem_insert_self _ _
  refine ⟨v,z,fun b hb => ?_⟩
  rw [← sub_lt_iff_lt_add',← exp_lt_exp,exp_log (Zpos z b)]
  rcases le_or_gt b B with w|w
  · exact f (subset_insert (0:ℤ) s) (u ⟨hb,w⟩)
  have m : lead L-b*L^2 < 0 := by
    have y := (div_lt_iff₀ (sq_pos_of_pos lo)).mp w
    linarith only [y,le_abs_self (lead L)]
  have h : 1 ≤ Z v b := (stationary b).symm.le.trans
    (single_le_sum (fun i _ => (boltz_pos b i).le) z)
  exact (exp_lt_one_iff.mpr m).trans_le h

theorem finite (lo : 0 < L) :
    ∃ (n : ℕ) (_ : NeZero n) (C : Clock n) (μ : Measure Interval)
      (_ : IsProbabilityMeasure μ),
      C.quiet (C.source.average μ) ∧ C.source.budget L ∧ lead L < C.source.information μ := by
  obtain ⟨s,z,h⟩ := one_set lo
  exact supplies z lo h

def correction (L : ℝ) := log (1+√(2*π)/L)

theorem sandwich (lo : 0 < L) :
    (∃ (n : ℕ) (_ : NeZero n) (C : Clock n) (μ : Measure Interval)
      (_ : IsProbabilityMeasure μ),
      C.quiet (C.source.average μ) ∧ C.source.budget L ∧ lead L < C.source.information μ) ∧
    ∀ (d : ℕ) [NeZero d] (C : Clock d) (R : Orbit C) (μ : Measure Interval)
      [IsProbabilityMeasure μ], R.path.budget L →
        R.path.information μ ≤ lead L + correction L := by
  refine ⟨finite lo,fun d _ C R μ _ b => (Heat.simple R μ lo b).trans_eq ?_⟩
  rw [lead,correction,add_assoc,← Real.log_mul (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

end
end ModularTime.Lattice
