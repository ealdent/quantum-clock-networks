import EscapeLimits
import WeightOrderSquares
import WeightDomainCharacter

/-! # Order-positive characters on actual ADM polynomial waves -/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight Weight.OrderTest Filter
open Wheeler.Poly (Uses ev)
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {B : Set ℝ} {c : ℝ} (hc : c ∈ B)

include hc in
theorem poly_limit {p : Poly L} (hp : Uses (Allowed B) p) :
    Tendsto (fun s => ev (region.calculus.value (path c s)) p) atTop (𝓝 (ev (assignment c) p)) := by
  induction p with
  | lit => exact tendsto_const_nhds
  | atom => exact label_limit hc hp
  | add _ _ ih ik => exact (ih hp.1).add (ik hp.2)
  | mul _ _ ih ik => exact (ih hp.1).mul (ik hp.2)

include hc in
theorem consistent : Consistent (Allowed B) (assignment c) := by
  intro p q hp hq e
  refine tendsto_nhds_unique (poly_limit hc hp) ((poly_limit hc hq).congr' ?_)
  exact Eventually.of_forall fun s => (e (path c s)).symm

def state : ↥(domain (Allowed B)) →ₗ[ℂ] ℂ := evalAt (consistent hc)

theorem character : Character (state hc) := evalAt_character (consistent hc)

theorem normalized : state hc (unit (Allowed B)) = 1 := (character hc).unit

theorem limit (p : domain (Allowed B)) :
    Tendsto (fun s => p.val.val (path c s)) atTop (𝓝 (state hc p)) := by
  obtain ⟨a,b,ha,hb,e⟩ := p.property
  rw [state,evalAt_apply _ _ ha hb e,e]
  exact ((Complex.continuous_ofReal.tendsto _).comp (poly_limit hc ha)).add
    (((Complex.continuous_ofReal.tendsto _).comp (poly_limit hc hb)).const_mul Complex.I)

theorem positive : OrderPositive (state hc) := by
  intro p hp
  have h := limit hc p
  have hre := (Complex.continuous_re.tendsto _).comp h
  have him := (Complex.continuous_im.tendsto _).comp h
  refine ⟨(state hc p).re,ge_of_tendsto hre ?_,?_⟩
  · refine Eventually.of_forall fun s => ?_
    obtain ⟨r,hr,e⟩ := hp (path c s)
    exact show 0 ≤ (p.val.val (path c s)).re by rwa [e,Complex.ofReal_re]
  · apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im]
      refine tendsto_nhds_unique him
        (tendsto_const_nhds.congr' ?_)
      refine Eventually.of_forall fun s => ?_
      obtain ⟨r,_,e⟩ := hp (path c s)
      exact show 0 = (p.val.val (path c s)).im by rw [e,Complex.ofReal_im]

theorem state_scalar : state hc (label (scalar_allowed B)) = (c:ℂ) := by
  unfold state label
  rw [evalAt_atom _ (scalar_allowed B),assignment_scalar]

theorem injective (B : Set ℝ) :
    Function.Injective (fun c : B => state c.property) := by
  intro c d e
  change state c.property = state d.property at e
  apply Subtype.ext
  apply Complex.ofReal_injective
  rw [← state_scalar c.property,← state_scalar d.property,e]

theorem inverse_allowed (B : Set ℝ) : Allowed B metric.w := (kill_inverse B 0).1

theorem state_inverse : state hc (label (inverse_allowed B)) = 0 := by
  unfold state label
  rw [evalAt_atom _ (inverse_allowed B),(kill_inverse B c).2,Complex.ofReal_zero]

theorem inverse_positive (z : Q) : 0 < region.calculus.value z metric.w := by
  by_contra! h
  linarith [volume_inverse_bound z,mul_nonpos_of_nonneg_of_nonpos (volume_positive z).le h]

theorem not_evaluation (z : Q) :
    state hc (label (inverse_allowed B)) ≠ (label (inverse_allowed B)).val.val z := by
  rw [state_inverse,label_val]
  exact (Complex.ofReal_ne_zero.mpr (inverse_positive z).ne').symm

include hc in
theorem volume_excluded : atom metric.v ∉ domain (Allowed B) := by
  intro h
  have d := (Complex.continuous_re.tendsto _).comp (limit hc ⟨_,h⟩)
  apply not_tendsto_atTop_of_tendsto_nhds d
  change Tendsto (fun s => ((atom metric.v).val (path c s)).re) atTop atTop
  simp_rw [atom_apply,Complex.ofReal_re]
  exact volume_blowup c

#print axioms consistent
#print axioms character
#print axioms limit
#print axioms positive
#print axioms injective
#print axioms not_evaluation
#print axioms volume_excluded
end ADM.Quantum.Escape
