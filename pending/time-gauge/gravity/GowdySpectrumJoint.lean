import GowdySpectrumEdges

/-!
# Signed spacings from joint spectral extrema alone

The inputs are a graph and the fixed rotations. No mode energies,
initial-area parameter, endpoint labels or preferred vacuum enter
the definition of a spacing.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Occupation Calibration

open Classical in
def spacing (T : Observable) (i j : ℕ) : ℝ :=
  if BddBelow (levels T) then Back.period/2 * (sInf (sector T i j) - sInf (levels T))
  else Back.period/2 * (sSup (sector T i j) - sSup (levels T))

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem reverse_levels (r : ℝ) :
    r ∈ levels (accumulated hs ht ha).metricMean ↔
      -r ∈ levels (accumulated hs ha ht).metricMean := by
  simp only [levels,Set.mem_setOf_eq,IsEigenvalue,reverse_graph hs ha ht,Complex.ofReal_neg,neg_smul]

theorem reverse_sector (i j : ℕ) (r : ℝ) :
    r ∈ sector (accumulated hs ht ha).metricMean i j ↔
      -r ∈ sector (accumulated hs ha ht).metricMean i j := by
  simp only [sector,Set.mem_setOf_eq,reverse_graph hs ha ht,Complex.ofReal_neg,neg_smul]

theorem reverse_unbounded (h : a < t) : ¬BddBelow (levels (accumulated hs ht ha).metricMean) := by
  rintro ⟨r,hr⟩
  let A := accumulated hs ha ht
  obtain ⟨i,hi⟩ := (freq_tendsto.eventually
    (eventually_gt_atTop ((-r - edge A)*Back.period/(2*(t-a))))).exists
  have hlev : eigenvalue A (pairAt i) ∈ levels A.metricMean :=
    ((strict hs ha ht h).resolution.eigenvalue_iff _).mpr ⟨_,rfl⟩
  have hb : r ≤ -eigenvalue A (pairAt i) :=
    hr ((reverse_levels hs ha ht _).mpr (by rw [neg_neg]; exact hlev))
  rw [pair_energy] at hb
  rw [div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h))] at hi
  have hf : (t-a) * (freq i/2) ≤ frequency (A.F i) :=
    integrated_frequency (freq_pos i) hs ha h
  have hex : (-r - edge A) < 4*frequency (A.F i)/Back.period := by
    rw [lt_div_iff₀ positive_period]
    linarith
  linarith

theorem bounded_forward (h : a < t) : BddBelow (levels (accumulated hs ha ht).metricMean) :=
  ⟨_,(ground_min (strict hs ha ht h)).2⟩

theorem reverse_spacing (h : a < t) (i j : ℕ) (hne : i ≠ j) :
    spacing (accumulated hs ht ha).metricMean i j =
    -spacing (accumulated hs ha ht).metricMean i j := by
  have h₀ := ground_min (strict hs ha ht h)
  have h₁ := minimum (strict hs ha ht h) hne
  have hr₀ : IsGreatest (levels (accumulated hs ht ha).metricMean) (-edge (accumulated hs ha ht)) := by
    refine ⟨(reverse_levels hs ha ht _).mpr (by rw [neg_neg]; exact h₀.1),fun r e => ?_⟩
    exact le_neg.mpr (h₀.2 ((reverse_levels hs ha ht r).mp e))
  have hr₁ : IsGreatest (sector (accumulated hs ht ha).metricMean i j)
      (-lineValue (accumulated hs ha ht) i j) := by
    refine ⟨(reverse_sector hs ha ht _ _ _).mpr (by rw [neg_neg]; exact h₁.1),fun r e => ?_⟩
    exact le_neg.mpr (h₁.2 ((reverse_sector hs ha ht i j r).mp e))
  rw [spacing,spacing,if_neg (reverse_unbounded hs ha ht h),if_pos (bounded_forward hs ha ht h),
    h₀.csInf_eq,h₁.csInf_eq,hr₀.csSup_eq,hr₁.csSup_eq]
  ring

theorem equal_spacing (i j : ℕ) (hne : i ≠ j) :
    spacing (accumulated hs ha ha).metricMean i j = 0 := by
  let A := accumulated hs ha ha
  have h0 : IsLeast (levels A.metricMean) 0 := by
    constructor
    · exact ⟨Physical.vacuum,vacuum_ne_zero,(equal_graph hs ha _ _).mpr (by simp)⟩
    · intro r hr
      obtain ⟨w,hw⟩ := (spectral_values hs ha ha r).mp hr
      simp [reading] at hw
      exact le_of_eq (Complex.ofReal_injective hw)
  have h1 : IsLeast (sector A.metricMean i j) 0 := by
    constructor
    · let w := extremal hne
      have hl : Has i (freq j) (ket0 w) := by
        intro δ
        change rotate _ (vector w.val) = _ • vector w.val
        rw [mode_rotation]
        simp [w,extremal,left hne,Circular.charge,freq]
      have hr : Has j (-freq i) (ket0 w) := by
        intro δ
        change rotate _ (vector w.val) = _ • vector w.val
        rw [mode_rotation]
        simp [w,extremal,right hne,Circular.charge,freq]
      exact ⟨ket0 w,norm_ne_zero_iff.mp ((fixed_orthonormal.1 w).trans_ne one_ne_zero),
        (equal_graph hs ha _ _).mpr (by simp),hl,hr⟩
    · rintro r ⟨x,hx,hg,_⟩
      exact h0.2 (show r ∈ levels A.metricMean from ⟨x,hx,hg⟩)
  rw [spacing,if_pos (show BddBelow (levels A.metricMean) from ⟨_,h0.2⟩),
    h0.csInf_eq,h1.csInf_eq,sub_self,mul_zero]

theorem forward_spacing (h : a < t) (i j : ℕ) (hne : i ≠ j) :
    spacing (accumulated hs ha ht).metricMean i j = combination (line hs ha ht) i j := by
  rw [spacing,if_pos (bounded_forward hs ha ht h),(minimum (strict hs ha ht h) hne).csInf_eq,
    (ground_min (strict hs ha ht h)).csInf_eq,lineValue]
  simp only [combination,forward_line hs ha ht h]
  have hp := positive_period.ne'
  field_simp
  ring

theorem joint_spacing (i j : ℕ) (hne : i ≠ j) :
    spacing (accumulated hs ha ht).metricMean i j = combination (line hs ha ht) i j := by
  rcases lt_trichotomy a t with h|h|h
  · exact forward_spacing hs ha ht h i j hne
  · subst t
    rw [equal_spacing hs ha i j hne]
    simp [combination,line,reading]
  · rw [reverse_spacing hs ht ha h i j hne,forward_spacing hs ht ha h i j hne,combination,
      combination,reverse_line hs ha ht,reverse_line hs ha ht]
    ring

#print axioms reverse_unbounded
#print axioms reverse_spacing
#print axioms equal_spacing
#print axioms joint_spacing
end Charges
end ADM.Gowdy.Operator.Spectrum
