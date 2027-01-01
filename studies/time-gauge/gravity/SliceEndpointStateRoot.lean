import SliceEndpointUniformBase

/-! # Continuous divided differences for roots of a signed endpoint band -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000



namespace Band
variable {Ω : Type} [TopologicalSpace Ω] (p : Band Ω)

def mid : C(Ω,ℝ) :=
  ⟨fun ξ => (p.a ξ + p.b ξ) / 2,by fun_prop⟩

def widthSq : C(Ω,ℝ) :=
  ⟨fun ξ => halfSq (p.a ξ) (p.b ξ),by unfold halfSq; fun_prop⟩

private def denom (a b t : ℝ) : ℝ :=
  Real.sqrt (q a b t) + (1 - (a+b)/2*t)

/-- The cutoff makes the continuous extensions total. Near zero it
is inactive simultaneously on the whole compact parameter space. -/
def ddTwo (t : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => -p.widthSq ξ / max 1 (denom (p.a ξ) (p.b ξ) t),by
    apply Continuous.div
    · fun_prop
    · unfold denom q
      fun_prop
    · intro ξ
      exact (lt_max_of_lt_left zero_lt_one).ne'⟩

def ddOne (t : ℝ) : C(Ω,ℝ) := -p.mid + t • p.ddTwo t

def ddThree (t : ℝ) : C(Ω,ℝ) := p.ddTwo t * (p.mid - (t/2) • p.ddTwo t)

def ddFour (t : ℝ) : C(Ω,ℝ) :=
  p.mid * p.ddThree t - (1/2 : ℝ) • (p.ddTwo t * p.ddTwo t)

theorem continuous_ddTwo : Continuous p.ddTwo := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × Ω =>
    -p.widthSq z.2 / max 1 (denom (p.a z.2) (p.b z.2) z.1))
  apply Continuous.div
  · fun_prop
  · unfold denom q
    fun_prop
  · intro _
    exact (lt_max_of_lt_left zero_lt_one).ne'

theorem continuous_ddOne : Continuous p.ddOne := by
  unfold ddOne
  exact continuous_const.add (continuous_id.smul p.continuous_ddTwo)

theorem continuous_ddThree [CompactSpace Ω] : Continuous p.ddThree := by
  unfold ddThree
  exact p.continuous_ddTwo.mul
    (continuous_const.sub ((continuous_id.div_const _).smul p.continuous_ddTwo))

theorem continuous_ddFour [CompactSpace Ω] : Continuous p.ddFour := by
  unfold ddFour
  exact (continuous_const.mul p.continuous_ddThree).sub
    ((p.continuous_ddTwo.mul p.continuous_ddTwo).const_smul _)

private theorem divide {a b t : ℝ} (hq : 0 < q a b t) (hd : 1 < denom a b t) :
    let z := -halfSq a b / max 1 (denom a b t)
    let m := (a+b)/2
    Real.sqrt (q a b t) = 1+t*(-m+t*z) ∧
    z = -halfSq a b/2 + t*(z*(m - (t/2)*z)) := by
  intro z m
  have h0 := (zero_lt_one.trans hd).ne'
  have hz : z * denom a b t = -halfSq a b := by
    unfold z
    rw [max_eq_right hd.le,div_mul_cancel₀ _ h0]
  have hh : Real.sqrt (q a b t) = 1+t*(-m+t*z) := by
    apply mul_right_cancel₀ h0
    have he := Real.sq_sqrt hq.le
    unfold denom at hz ⊢
    unfold m
    have he' : q a b t - (1-(a+b)/2*t)^2 + halfSq a b*t^2 = 0 := by unfold q halfSq; ring
    linear_combination he - t^2 * hz + he'
  refine ⟨hh,?_⟩
  unfold denom at hz
  rw [hh] at hz
  change z * (1 + t * (-m + t*z) + (1 - m*t)) = -halfSq a b at hz
  linear_combination hz/2

theorem ddTwo_zero : p.ddTwo 0 = (-1/2:ℝ) • p.widthSq := by
  ext ξ
  simp only [ddTwo,ContinuousMap.coe_mk,denom,q,mul_zero,sub_zero,one_mul,Real.sqrt_one,
    ContinuousMap.smul_apply,smul_eq_mul]
  rw [max_eq_right (by norm_num : (1:ℝ) ≤ 1+1)]
  ring

theorem ddOne_zero : p.ddOne 0 = -p.mid := by simp [ddOne]

theorem ddThree_zero : p.ddThree 0 = (-1/2:ℝ) • (p.widthSq * p.mid) := by
  simp [ddThree,p.ddTwo_zero]

theorem ddFour_zero : p.ddFour 0 =
    (-1/8:ℝ) • (p.widthSq * ((4:ℝ) • (p.mid*p.mid) + p.widthSq)) := by
  rw [ddFour,p.ddThree_zero,p.ddTwo_zero]
  ext ξ
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sub_apply,ContinuousMap.add_apply]
  ring

variable [CompactSpace Ω]

theorem divided : ∀ᶠ t in 𝓝 (0:ℝ),
    p.root t = p.r + t • (p.r * p.ddOne t) ∧
    p.ddOne t = p.ddOne 0 + t • p.ddTwo t ∧
    p.ddTwo t = p.ddTwo 0 + t • p.ddThree t ∧
    p.ddThree t = p.ddThree 0 + t • p.ddFour t := by
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ ∈ (univ : Set Ω), 1 < denom (p.a ξ) (p.b ξ) t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    have hc : Continuous (fun z : ℝ × Ω => denom (p.a z.2) (p.b z.2) z.1) := by
      unfold denom q
      fun_prop
    exact (hc.continuousAt (x:=(0,ξ))).eventually (lt_mem_nhds (by simp [denom,q]))
  filter_upwards [p.positive_near,hd] with t hq hD
  have ht (ξ : Ω) := divide (hq ξ) (hD ξ (mem_univ _))
  have he : p.ddTwo t = p.ddTwo 0 + t • p.ddThree t := by
    rw [p.ddTwo_zero]
    ext ξ
    convert (ht ξ).2 using 1
    change (-1/2) * p.widthSq ξ + t * p.ddThree t ξ =
      -p.widthSq ξ / 2 + t * p.ddThree t ξ
    ring
  refine ⟨?_,by rw [p.ddOne_zero]; rfl,he,?_⟩
  · ext ξ
    change p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t) = p.r ξ + t*(p.r ξ*p.ddOne t ξ)
    rw [show Real.sqrt (q (p.a ξ) (p.b ξ) t) = 1 + t * p.ddOne t ξ from (ht ξ).1]
    ring
  · rw [ddFour,ddThree,ddThree]
    ext ξ
    have ht' : p.ddTwo t ξ = p.ddTwo 0 ξ + t * p.ddThree t ξ :=
      congrArg (fun F : C(Ω,ℝ) => F ξ) he
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.mul_apply,ContinuousMap.sub_apply,zero_div,zero_mul,sub_zero]
    rw [ddThree] at ht'
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply] at ht'
    linear_combination p.mid ξ * ht'

#print axioms continuous_ddTwo
#print axioms divided
#print axioms ddFour_zero
end Band
end ADM.Slice.Endpoint
