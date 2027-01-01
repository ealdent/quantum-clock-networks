import SliceFluxResponse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth periodic localization with a gap at the support boundary -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000

namespace Patch

/-- A common compact box representative, with the box centered on the
chosen lift rather than the origin. -/
def box (x : Point) := Icc (fun i => x i - π) (fun i => x i + π)

theorem representative (x y : Point) : ∃ z ∈ box x, ∀ f : R, eval z f = eval y f := by
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos
    (y i) (x i - π)).exists
  let t := ∑ i, n i • ((2 * π) • TorusSpace.axis i)
  have he (i : Fin 3) : (y-t) i ∈ Icc (x i-π) (x i+π) := by
    have et : t i = n i • (2 * π) := by
      simp [t,Finset.sum_apply,TorusSpace.axis,zsmul_eq_mul,mul_comm]
    rw [Pi.sub_apply,et,show x i + π = x i - π + 2*π by ring]
    exact Ico_subset_Icc_self (hn i)
  refine ⟨y-t,⟨fun i => (he i).1,fun i => (he i).2⟩,fun f => ?_⟩
  have ht : Function.Periodic (fun z => eval z f) t := by
    unfold t
    rw [Fin.sum_univ_three]
    exact (((TorusSpace.periodic f 0).zsmul (n 0)).add_period
      ((TorusSpace.periodic f 1).zsmul (n 1))).add_period
        ((TorusSpace.periodic f 2).zsmul (n 2))
  exact ht.sub_eq y

def gauge (x : Point) : R :=
  ⟨fun y => ∑ i, (1 - Real.cos (y i-x i)), by
    constructor
    · simp only [Fin.sum_univ_three]
      fun_prop
    · intro i y
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j
      · simp only [h,Pi.add_apply,Pi.smul_apply,TorusSpace.axis,ite_true,smul_eq_mul,mul_one,
          add_sub_right_comm,Real.cos_add_two_pi]
      · simp [TorusSpace.axis,h]⟩

theorem gauge_self (x : Point) : eval x (gauge x) = 0 := by
  change (∑ i, (1 - Real.cos (x i-x i))) = 0
  simp

theorem gauge_pos {x y : Point} (hy : y ∈ box x) (hne : y ≠ x) :
    0 < eval y (gauge x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change 0 < ∑ j, (1 - Real.cos (y j-x j))
  refine Finset.sum_pos' (fun j _ => sub_nonneg.mpr (Real.cos_le_one _))
    ⟨i,Finset.mem_univ _,sub_pos.mpr ((Real.cos_le_one _).lt_of_ne ?_)⟩
  have hm := show x i - π ≤ y i from hy.1 i
  have hp := show y i ≤ x i + π from hy.2 i
  intro h
  exact hi (sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos] : -(2 * π) < y i - x i) (by linarith [Real.pi_pos])).mp h))

/-- A periodic property holding in a cover neighborhood holds on some
positive sublevel set of the circular gauge. -/
theorem tube {x : Point} {P : Point → Prop} (hp : ∀ᶠ y in 𝓝 x, P y)
    (he : ∀ y z, (∀ f : R, eval y f = eval z f) → P y → P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, eval y (gauge x) < r → P y := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hp
  have hc : IsCompact (box x \ U) := isCompact_Icc.diff ho
  by_cases h : (box x \ U).Nonempty
  · obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn h (smooth (gauge x)).continuous.continuousOn
    refine ⟨_,gauge_pos hz.1 (fun e => hz.2 (e.symm ▸ hx)),?_⟩
    intro y hy
    obtain ⟨v,hv,ev⟩ := representative x y
    apply he v y ev
    apply hU
    by_contra hv'
    exact (not_lt_of_ge (hmin (show v ∈ box x \ U from ⟨hv,hv'⟩))) ((ev _).trans_lt hy)
  refine ⟨1,zero_lt_one,?_⟩
  intro y _
  obtain ⟨v,hv,ev⟩ := representative x y
  exact he v y ev (hU (by by_contra hv'; exact h ⟨v,hv,hv'⟩))

def taper (x : Point) (r : ℝ) : R :=
  ⟨fun y => Real.smoothTransition (2 - 4 * eval y (gauge x) / r),
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul (smooth (gauge x))).div_const _)),
    fun i y => congrArg (fun z => Real.smoothTransition (2 - 4*z/r))
      (TorusSpace.periodic (gauge x) i y)⟩

theorem localized {x : Point} {P : Point → Prop} (hp : ∀ᶠ y in 𝓝 x, P y)
    (he : ∀ y z, (∀ f : R, eval y f = eval z f) → P y → P z) :
    ∃ b : R, (∀ y, eval y b ∈ Icc (0:ℝ) 1) ∧ (∀ᶠ y in 𝓝 x, eval y b = 1) ∧
      ∀ y, (∀ᶠ z in 𝓝 y, eval z b = 0) ∨ (∀ᶠ z in 𝓝 y, P z) := by
  obtain ⟨r,hr,h⟩ := tube hp he
  have hc := (smooth (gauge x)).continuous
  refine ⟨taper x r,fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · have h₀ : eval x (gauge x) < r/4 := by rw [gauge_self]; positivity
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with y hy
    apply Real.smoothTransition.one_of_one_le
    change eval y (gauge x) < r/4 at hy
    exact (le_sub_iff_add_le.mpr (by
      have hx : 4 * eval y (gauge x) / r ≤ 1 := (div_le_one hr).mpr (by linarith)
      linarith))
  intro y
  rcases lt_or_ge (eval y (gauge x)) r with hy | hy
  · right
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hy)] with z hz using h z hz
  left
  have h₁ : r/2 < eval y (gauge x) := by linarith
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₁)] with z hz
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by
    change r/2 < eval z (gauge x) at hz
    linarith))

#print axioms tube
#print axioms localized
end Patch

/-- The graph is constant on a neighborhood of the entire support,
including the boundary of the periodic test. -/
theorem local_cut {V : R} {x : Point} (hv : ∀ᶠ y in 𝓝 x, eval y V = eval x V) :
    ∃ b : R, eval x b ≠ 0 ∧ ∀ y, (∀ᶠ z in 𝓝 y, eval z b = 0) ∨
      (∀ᶠ z in 𝓝 y, eval z V = eval x V) := by
  obtain ⟨b,_,hb,ha⟩ := Patch.localized hv (fun y z e h => (e V).symm.trans h)
  exact ⟨b,ne_of_eq_of_ne hb.self_of_nhds one_ne_zero,ha⟩

#print axioms local_cut
end ADM.Slice.GraphFlux
