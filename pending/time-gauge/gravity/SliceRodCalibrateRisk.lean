import SliceRodCalibrateVariance

/-! # A finite-sample risk inequality for either error in a two-number report -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

namespace Joint

open MeasureTheory
open scoped NNReal
open AntiWick.Infinite (analyze law diagonal_integrable)
variable {δ : ℝ} (g : Mesh.Grid 1 δ) {A B : Detector} {K : ℝ≥0}
  {D : ℝ × ℝ → ℝ × ℝ} {r η : ℝ}

/-- Report launch magnitude and retain the time sign. -/
def absFirst (x : ℝ × ℝ) : ℝ × ℝ := (|x.1|,x.2)

theorem absFirst_le (x y : ℝ × ℝ) : dist (absFirst x) (absFirst y) ≤ dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq (x:=x.1)]
  exact max_le_max (abs_abs_sub_abs_le_abs_sub _ _) le_rfl

def report (D : ℝ × ℝ → ℝ × ℝ) (i : Index g) : ℝ × ℝ := absFirst (D (raw g i))

def bad (D : ℝ × ℝ → ℝ × ℝ) (truth : ℝ × ℝ) (η : ℝ) : Finset (Index g) :=
  Finset.univ.filter fun i => η ≤ dist (report g D i) truth

theorem bad_iff (D : ℝ × ℝ → ℝ × ℝ) (b t η : ℝ) (i : Index g) :
    i ∈ bad g D (|b|,t) η ↔
      η ≤ |(report g D i).1 - (|b|)| ∨ η ≤ |(report g D i).2 - t| := by
  simp [bad,Prod.dist_eq,Real.dist_eq]

def risk (A B : Detector) (D : ℝ × ℝ → ℝ × ℝ) (truth : ℝ × ℝ) (η h : ℝ) (x : ↥neutral) :=
  ∑ i ∈ bad g D truth η, Sample.ev x (meter g A B h i)

theorem risk_nonneg (A B : Detector) (D : ℝ × ℝ → ℝ × ℝ) (truth : ℝ × ℝ)
    (η h : ℝ) (x : ↥neutral) : 0 ≤ risk g A B D truth η h x :=
  Finset.sum_nonneg fun i _ => (povm g A B h).positive i x

theorem misses (hA : A.cap ≤ 1) (hB : B.cap ≤ 1) (hd : LipschitzWith K D)
    (hr : 0 < r) (hg : δ ≤ r) (he : (K:ℝ) * (2*r) < η)
    (z : Labels) (y : ℝ × ℝ) (hm : tag g A B z ∈ bad g D (absFirst (D y)) η) :
    r^2 ≤ (A.value z - y.1)^2 + (B.value z - y.2)^2 := by
  have h₀ : r ≤ dist (A.value z,B.value z) y := by
    by_contra! h
    have h₁ : dist (raw g (tag g A B z)) y ≤ 2*r := by
      apply (dist_triangle _ (A.value z,B.value z) _).trans
      linarith only [h,tag_error g A B hA hB z,hg]
    have h₂ := (absFirst_le (D (raw g (tag g A B z))) (D y)).trans
      ((hd.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h₁ K.coe_nonneg))
    exact ((Finset.mem_filter.mp hm).2.not_gt (h₂.trans_lt he))
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h₀
  rcases le_max_iff.mp h₀ with h | h
  · exact (pow_le_pow_left₀ hr.le h 2).trans
      (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  · exact (pow_le_pow_left₀ hr.le h 2).trans
      (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- This estimate holds for every vector, without any semiclassical hypotheses. -/
theorem risk_bound (hA : A.cap ≤ 1) (hB : B.cap ≤ 1) (hd : LipschitzWith K D)
    (hr : 0 < r) (hg : δ ≤ r) (he : (K:ℝ) * (2*r) < η)
    (h : ℝ) (x : ↥neutral) (y : ℝ × ℝ) :
    r^2 * risk g A B D (absFirst (D y)) η h x ≤
      variance A h x y.1 + variance B h x y.2 := by
  let S := bad g D (absFirst (D y)) η
  let f := fun z => if tag g A B (Real.sqrt h • z) ∈ S then (1:ℝ) else 0
  have hf : Measurable f := by
    have hx : Measurable (fun z : Labels => Real.sqrt h • z) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply _).const_smul _
    exact Measurable.ite (((tag_measurable g A B).comp hx) S.measurableSet)
      measurable_const measurable_const
  have hb : ∀ z, |f z| ≤ 1 := by intro z; unfold f; split <;> simp
  rw [risk,born,← integral_const_mul,variance,variance,
    ← integral_add (variance_integrable A h x y.1) (variance_integrable B h x y.2)]
  apply integral_mono ((diagonal_integrable f hf hb x.val).const_mul (r^2))
    ((variance_integrable A h x y.1).add'' (variance_integrable B h x y.2))
  intro z
  dsimp only [f]
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split
  · rename_i hm
    rw [mul_one]
    exact misses g hA hB hd hr hg he _ _ hm
  · rw [mul_zero]; positivity

#print axioms risk_nonneg
#print axioms misses
#print axioms risk_bound
end Joint
end ADM.Slice.Rod.StripeClock
