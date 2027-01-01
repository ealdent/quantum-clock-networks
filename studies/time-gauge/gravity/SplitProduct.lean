import WideAction

/-! # Two independently regulated normal actions

The first displacement e and second displacement d may vary independently.
The nonresonant filter removes the four planes e = 0, d = 0, d = e and
d = −e. Near the origin this also avoids coincidences modulo the periods.
The continuous regular continuation identifies the limit, without
evaluating the full contact terms at resonance.
-/
noncomputable section
open TorusSpace Filter
open scoped Topology
namespace Wheeler

def Nonresonant : Set (Point × Point) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧ p.2 ≠ -p.1}

def GraphFree (p : Point × Point) : Prop :=
  (∀ x : Point, Distinct x (x+p.1)) ∧
    (∀ t, Offset p.1 t → ∀ x : Point, Distinct (x+t) (x+p.2))

private theorem separate_path (f : Point × Point → Point)
    (hc : Continuous f) (hz : f 0 = 0)
    (hn : ∀ p ∈ Nonresonant, f p ≠ 0) :
    ∀ᶠ p in 𝓝[Nonresonant] 0, ∀ x : Point, Distinct x (x + f p) := by
  have h : Tendsto f (𝓝[Nonresonant] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [hz] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Nonresonant))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact hn p hp
  exact h.eventually distinct_near

theorem graphs_free : ∀ᶠ p in 𝓝[Nonresonant] 0, GraphFree p := by
  have he := separate_path Prod.fst continuous_fst rfl (fun _ h => h.1)
  have hd := separate_path Prod.snd continuous_snd rfl (fun _ h => h.2.1)
  have hm := separate_path (fun p => p.2 - p.1) (continuous_snd.sub continuous_fst)
    (sub_self _) (fun _ h => sub_ne_zero.mpr h.2.2.1)
  have hp := separate_path (fun p => p.2 - -p.1) (continuous_snd.sub continuous_fst.neg)
    (by simp) (fun _ h => sub_ne_zero.mpr h.2.2.2)
  filter_upwards [he,hd,hm,hp] with p a b c d
  refine ⟨a,?_⟩
  intro t ht x
  rcases ht with rfl | rfl | rfl
  · rw [add_zero]
    exact b x
  · have q := c (x+p.1)
    rwa [show x + p.1 + (p.2 - p.1) = x + p.2 by abel] at q
  · have q := d (x + -p.1)
    rwa [show x + -p.1 + (p.2 - -p.1) = x + p.2 by abel] at q

theorem nonresonant_swap :
    Tendsto (Prod.swap : Point × Point → Point × Point)
      (𝓝[Nonresonant] 0) (𝓝[Nonresonant] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_swap.continuousAt.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact ⟨hp.2.1,hp.1,Ne.symm hp.2.2.1,fun h => hp.2.2.2 (by simpa using (congrArg Neg.neg h).symm)⟩

/-- A concrete two-sided path demonstrates nonvacuity of the filter. -/
theorem distinct_axes :
    Tendsto (fun t : ℝ => (t • axis 0,t • axis 1)) (𝓝[≠] 0) (𝓝[Nonresonant] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Continuous (fun t : ℝ => (t • axis 0,t • axis 1)) := by fun_prop
    simpa only [zero_smul, Prod.mk_zero_zero] using (h.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ (0:ℝ) := ht
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      exact hn (by simpa [axis] using congrFun h 0)
    · intro h
      exact hn (by simpa [axis] using congrFun h 1)
    · intro h
      exact hn (by simpa [axis] using congrFun h 1)
    · intro h
      exact hn (by simpa [axis] using congrFun h 1)

theorem nonresonant_neBot : NeBot (𝓝[Nonresonant] 0) := distinct_axes.neBot

namespace Region
open Poly
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J) (k l : B.Kernel)
  (z : B.Config) (U V : B.Form) (ψ : Domain.Wave B.calculus.value)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

/-- k,V act first with displacement p.1, then l,U with displacement p.2. -/
def doubleAction (p : Point × Point) : Domain.Wave B.calculus.value →ₗ[ℂ] ℂ :=
  (B.secondSplit k l z U p.1 p.2).comp (B.firstSplit k V p.1)

theorem doubleAction_wave (p : Point × Point) (F G : Poly B.Form) :
    B.doubleAction k l z U V p (Domain.wave B.calculus.value F G) =
      (B.outerH k l z U (liftH V F) p : ℂ) + Complex.I * B.outerH k l z U (liftH V G) p := by
  rw [doubleAction, LinearMap.comp_apply, firstSplit_wave, secondSplit_wave]

theorem doubleAction_cont (h : JointAction (l.A z)) :
    Continuous (fun p => B.doubleAction k l z U V p ψ) := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
  simp only [doubleAction_wave]
  exact (Complex.continuous_ofReal.comp (B.outerH_cont k l z U h _)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (B.outerH_cont k l z U h _)))

theorem doubleAction_zero :
    B.doubleAction k l z U V 0 ψ =
    (Calculus.H B.locality (B.normal l U) (Calculus.H B.locality (B.normal k V) ψ)).val z := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
  rw [doubleAction_wave, Calculus.H_wave, Calculus.H_wave]
  change (B.outerH k l z U (liftH V F) (0,0) : ℂ) +
    Complex.I * B.outerH k l z U (liftH V G) (0,0) = _
  rw [B.outerH_zero k l z U V, B.outerH_zero k l z U V, relabel_liftH, relabel_liftH,
    B.splitH_zero z l U, B.splitH_zero z l U]
  rfl

theorem doubleAction_limit (h : JointAction (l.A z)) :
    Tendsto (fun p => B.doubleAction k l z U V p ψ) (𝓝[Nonresonant] 0)
      (𝓝 ((Calculus.H B.locality (B.normal l U) (Calculus.H B.locality (B.normal k V) ψ)).val z)) := by
  rw [← doubleAction_zero]
  exact (B.doubleAction_cont k l z U V ψ h).continuousAt.continuousWithinAt

#print axioms graphs_free
#print axioms nonresonant_swap
#print axioms distinct_axes
#print axioms nonresonant_neBot
#print axioms doubleAction_wave
#print axioms doubleAction_cont
#print axioms doubleAction_zero
#print axioms doubleAction_limit
end Region
end Wheeler
