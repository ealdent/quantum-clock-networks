import SliceHolonomyLaw

/-! # Mixed ordered action on two transported evaluation factors -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

def product (T : Transport E) (A : Surface) (x y : X) (μ ν : V →L[ℝ] ℝ)
    (v : E) (G : Surface) : E :=
  (μ (G x - A x) * ν (G y - A y)) • T.move G A v

omit [CompleteSpace E] in
theorem product_swap (T : Transport E) (A : Surface) (x y : X) (μ ν : V →L[ℝ] ℝ) (v : E) :
    product T A x y μ ν v = product T A y x ν μ v := by
  funext G
  rw [product,product,mul_comm]

variable {Ψ : ↥𝒟} {𝒞 : Submodule ℂ (Surface → E)}

/-- The inner evaluation only uses the vanishing principal rule, because
the outer pulse has left the inner event fixed. The domain supplying the
triangle limit can be entirely different from the product domain. -/
theorem inner_product (c : ClassData U F) (H : SmoothFamily F) (r : Radial T U 𝒞)
    (ha : A ∈ U) (hg : G ∈ U) (hp : Pulses P Q x y) (hQ : periodic Q)
    (hL : Principal T U M y (fun G ξ => deform (F ξ) Q 0 G) k L)
    (hv : Ψ.val = product T A x y μ ν v) (hy : G y = A y) :
    (L Ψ).val G = k • (M G y).avg (N F ν (jet G y))
      (μ (G x - A x) • T.move G A v) := by
  apply hL _ _ hg (by simp [hv,product,hy])
  intro ξ
  rw [hv,smul_smul]
  let q : Surface → ℝ := fun B => μ (B x - A x) * ν (B y - A y)
  refine radial_deriv (q := q) ?_ (r.triangle ha hg _ (c.varied _ hg _
    hp.smooth₂ hQ ξ) v)
  intro t
  simp [q,line_apply,deform,hp.left₂.self_of_nhds,hp.right₂.self_of_nhds,hy,
    H.N_apply _ (c.common _ hg y)]
  ring

theorem outer_product (c : ClassData U F) (H : SmoothFamily F) (r : Radial T U 𝒞)
    (hc : T.Coherent U M) (ha : A ∈ U) (hp : Pulses P Q x y) (hP : periodic P)
    (hQ : periodic Q) (hL : Principal T U M y (fun G ξ => deform (F ξ) Q 0 G) k L)
    (hv : Ψ.val = product T A x y μ ν v) (η : Ω) :
    let Y := line A (deform (F η) P 0 A)
    HasDerivAt (fun t => T.move A (Y t) ((L Ψ).val (Y t)))
      (N F μ (jet A x) η • (k • (M A y).avg (N F ν (jet A y)) v)) 0 := by
  intro Y
  have hd := (hasDerivAt_id' (0:ℝ)).smul_const
    (N F μ (jet A x) η • (k • (M A y).avg (N F ν (jet A y)) v))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [c.varied _ ha _ hp.smooth₁ hP η] with t ht
  have hy : Y t y = A y := (hp.still _ _ _).eq_of_nhds
  have hx : μ (Y t x - A x) = t * N F μ (jet A x) η := by
    rw [H.N_apply _ (c.common _ ha x)]
    simp [Y,line_apply,deform,hp.left₁.self_of_nhds]
  have hj : jet (Y t) y = jet A y := hp.preserved _ _ _
  change Y t ∈ U at ht
  rw [inner_product c H r ha ht hp hQ hL hv hy,hx,hj,map_smul,hc A ha _ ht y y hy.symm,
    smul_move,T.undo,ContinuousLinearMap.map_smul_of_tower,smul_comm k,smul_smul]

theorem ordered (c : ClassData U F) (H : SmoothFamily F) (r : Radial T U 𝒞)
    (hc : T.Coherent U M) (ha : A ∈ U) (hp : Pulses P Q x y) (hP : periodic P)
    (hQ : periodic Q) (hK : Principal T U M x (fun G ξ => deform (F ξ) P 0 G) k K)
    (hL : Principal T U M y (fun G ξ => deform (F ξ) Q 0 G) k L)
    (hv : Ψ.val = product T A x y μ ν v) :
    (K (L Ψ)).val A =
      (k*k) • (((M A x).avg (N F μ (jet A x)) * (M A y).avg (N F ν (jet A y))) v) := by
  have hz : (L Ψ).val A = 0 := by
    rw [inner_product c H r ha ha hp hQ hL hv rfl]
    simp
  rw [hK _ _ ha hz _ _ (outer_product c H r hc ha hp hP hQ hL hv),map_smul,smul_smul]
  rfl

#print axioms inner_product
#print axioms outer_product
#print axioms ordered
end ADM.Slice.Holonomy
