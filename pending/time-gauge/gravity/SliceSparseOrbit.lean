import SliceGroup

/-! # Uncountably many realizations determine the entire group orbit -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

open GroupLaw
variable {Z : ℝ → Op E}
theorem Orbit.fixed_of_zero (hu : GroupLaw U) (ho : Orbit U Y Z) (hd : WeakRate Z 0 t)
    (a b : ℝ) : Z a = Z b := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have hv (s : ℝ) : HasDerivAt (fun r => ⟪x,Z r y⟫_ℂ) 0 s := by
    simpa using ho.rate_translate hu hd (s-t) x y
  exact is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) a b

/-- No interval of fit times is assumed. One weak derivative anywhere
and one omitted energy expectation anywhere suffice for the dichotomy. -/
theorem Orbit.sparse (hu : GroupLaw U) (ho : Orbit U Y Z) (hd : WeakRate Z W t)
    {e : ℝ} (hm : ¬ Attains U r e) (hn : Z a ≠ Z b)
    (G : Pair.Field E) (g : ℝ → X → Block E) :
    {s | Fits G g s (Z s)}.Countable := by
  apply (ho.exceptional G g).mono
  intro s hs
  have hv := ho.rate_translate hu hd (s-t)
  rw [show t+(s-t) = s by ring] at hv
  exact ⟨hs,⟨hu.generator,hu.at_generator s⟩,⟨e,fun h => hm (hu.attains_translate h r)⟩,
    _,fun hz => hn (ho.fixed_of_zero hu (hz ▸ hv) a b),hv⟩

theorem Orbit.stationary (hu : GroupLaw U) (ho : Orbit U Y Z) (hd : WeakRate Z W t)
    {e : ℝ} (hm : ¬ Attains U r e)
    {ι : Type*} [Countable ι] {G : ι → Pair.Field E} {g : ι → ℝ → X → Block E}
    (hf : ¬ {s | ∃ i, Fits (G i) (g i) s (Z s)}.Countable) (s : ℝ) : Z s = Y := by
  have he : Z 0 = Y := by simpa only [hu.zero,one_mul,mul_one] using ho.inter 0
  apply Eq.trans _ he
  by_contra hn
  exact hf ((countable_iUnion fun i => ho.sparse hu hd hm hn (G i) (g i)).mono
    (fun _ hs => mem_iUnion.mpr hs))
#print axioms Orbit.fixed_of_zero
#print axioms Orbit.sparse
#print axioms Orbit.stationary

end ADM.Slice
