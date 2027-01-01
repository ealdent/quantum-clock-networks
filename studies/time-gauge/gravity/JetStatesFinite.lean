import JetStatesCloud

/-! # Cyclic realizations from finite lists of variances -/
noncomputable section
namespace ADM.Quantum.JetStates.Cloud
open JetWard HalfFock.Moments MeasureTheory Polynomial
open scoped NNReal InnerProductSpace
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

def atoms : List ℝ≥0 → Measure ℝ≥0
  | [] => 0
  | a::xs => Measure.dirac a + atoms xs

theorem moments (xs : List ℝ≥0) : HasMoments (atoms xs) := by
  induction xs with
  | nil => intro n; rw [atoms]; exact integrable_zero_measure
  | cons a xs ih =>
    intro n
    rw [atoms]
    exact (integrable_dirac (by finiteness)).add_measure (ih n)

theorem atoms_average (xs : List ℝ≥0) (p : ℂ[X]) :
    (∫ t : ℝ≥0, p.eval ((t:ℝ):ℂ) ∂atoms xs) = sum xs p := by
  induction xs with
  | nil => rw [atoms,integral_zero_measure,sum]
  | cons a xs ih =>
    rw [atoms,integral_add_measure (integrable_dirac (by finiteness))
      ((moments xs).polynomial p),integral_dirac,ih,sum]

theorem atoms_positive {xs : List ℝ≥0} (hx : 0 ∈ xs) : 0 < atoms xs {0} := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [atoms,Measure.add_apply]
    rcases List.mem_cons.mp hx with rfl|h
    · rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      exact zero_lt_one.trans_le le_self_add
    · exact (ih h).trans_le le_add_self

/-- Each sample includes an extra atom at variance one to guarantee a
strictly positive response on both sides of the comparison. -/
def law (xs : List ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal ((xs.length:ℝ)+1)⁻¹ • atoms (1::xs)

theorem allMoments (xs : List ℝ≥0) : HasMoments (law xs) :=
  fun n => (moments (1::xs) n).smul_measure ENNReal.ofReal_ne_top

theorem law_average (xs : List ℝ≥0) (p : ℂ[X]) :
    average (allMoments xs) p =
      ((((xs.length:ℝ)+1)⁻¹:ℝ):ℂ) * (p.eval 1 + sum xs p) := by
  change (∫ t : ℝ≥0, p.eval ((t:ℝ):ℂ) ∂law xs) = _
  rw [law,integral_smul_measure,atoms_average,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul,sum,NNReal.coe_one,Complex.ofReal_one]

theorem sum_one (xs : List ℝ≥0) : sum xs 1 = (xs.length:ℂ) := by
  induction xs with
  | nil => simp only [sum,List.length_nil,Nat.cast_zero]
  | cons a xs ih => rw [sum,eval_one,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem sum_X (xs : List ℝ≥0) : 0 ≤ (sum xs X).re := by
  induction xs with
  | nil => rw [sum,Complex.zero_re]
  | cons a xs ih =>
    rw [sum,eval_X,Complex.add_re,Complex.ofReal_re]
    exact add_nonneg a.property ih

instance probability (xs : List ℝ≥0) : IsProbabilityMeasure (law xs) := by
  have h := (law_average xs (X^0)).symm.trans (average_power _ _)
  simp only [pow_zero,eval_one,sum_one,integral_const,smul_eq_mul,mul_one,
    ← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_mul] at h
  rw [add_comm (1:ℝ) (xs.length:ℝ),inv_mul_cancel₀ (by positivity : (xs.length:ℝ)+1 ≠ 0)] at h
  rw [isProbabilityMeasure_iff,← ENNReal.toReal_eq_one_iff]
  exact Complex.ofReal_injective h.symm

variable (u : Interaction) (Λ : ℝ) (xs : List ℝ≥0)

theorem law_response : 0 < response (realize u Λ (allMoments xs)) := by
  rw [(realize_represents u Λ (allMoments xs)).mean (allMoments xs)]
  have h := (average_power (allMoments xs) 1).symm.trans (law_average xs _)
  simp only [pow_one,eval_X] at h
  have e := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    Complex.add_re,Complex.one_re] at e
  rw [e]
  exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg zero_lt_one (sum_X xs))

theorem law_kernel : LinearMap.ker (realize u Λ (allMoments xs)) = defects u Λ :=
  (realize_kinematic u Λ (allMoments xs)).minimal_kernel (law_response u Λ xs).ne'

theorem law_vector :
    (∃ v : Half.Classification.sector (allMoments xs), v ≠ 0 ∧
      ∀ N p, ⟪v,realize u Λ (allMoments xs) (Hcyc u Λ N p)⟫_ℂ = 0) ↔ 0 ∈ xs := by
  let h := realize_represents u Λ (allMoments xs)
  constructor
  · intro hv
    obtain ⟨r,hr,hb⟩ := (h.vector_test (allMoments xs) (probability xs)
      (realize_dense u Λ _)).mp hv
    by_contra hx
    have hn : 0 ∉ (1:ℝ≥0)::xs := by simp [hx]
    let q := nodes ((1:ℝ≥0)::xs)
    have hz : q.eval 1 = 0 := by
      simpa only [NNReal.coe_one,Complex.ofReal_one] using
        (nodes_zero (xs := (1:ℝ≥0)::xs) (a := 1) List.mem_cons_self)
    have hs : (square q).eval 1 = 0 := by rw [square,eval_mul,hz,mul_zero]
    have ht : sum xs (square q) = 0 :=
      sum_vanish xs q (fun a ha => nodes_zero (List.mem_cons_of_mem _ ha))
    have e := hb q
    rw [law_average,hs,ht,add_zero,mul_zero,Complex.zero_re] at e
    exact (mul_pos hr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (nodes_ne hn)))).not_ge e
  · intro hx
    apply (solution_iff_atomic _ (realize_kinematic u Λ _) (realize_dense u Λ _)).mpr
    refine ⟨_,allMoments xs,probability xs,h,?_⟩
    rw [measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [law,Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (atoms_positive (List.mem_cons_of_mem _ hx)).ne'

#print axioms probability
#print axioms law_response
#print axioms law_kernel
#print axioms law_vector
end ADM.Quantum.JetStates.Cloud
