import MovingGaugeGenerator

/-! # From one-sided form bounds to a genuine operator on the test range -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The evaluation map need not be injective. -/
structure Tests (D E : Type) [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : D →ₗ[ℂ] E
  total : DenseRange J

namespace Tests

variable (s : Tests D E)

theorem ext {x y : E} (h : ∀ a, ⟪x,s.J a⟫_ℂ = ⟪y,s.J a⟫_ℂ) : x = y := by
  have he : (fun z : E => ⟪x,z⟫_ℂ) = (fun z : E => ⟪y,z⟫_ℂ) :=
    s.total.equalizer (Continuous.inner continuous_const continuous_id)
      (Continuous.inner continuous_const continuous_id) (funext h)
  have hz := congrFun he (x-y)
  apply sub_eq_zero.mp
  rw [←inner_self_eq_zero (𝕜:=ℂ),inner_sub_left]
  exact sub_eq_zero.mpr hz

theorem represent [CompleteSpace E] {l : D →ₗ[ℂ] ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ a, ‖l a‖ ≤ C * ‖s.J a‖) :
    ∃ x : E, ‖x‖ ≤ C ∧ ∀ a, ⟪x,s.J a⟫_ℂ = l a := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective s.J.rangeRestrict
    s.J.range_rangeRestrict
  have hi (w : ↥(LinearMap.range s.J)) : s.J (r w) = w.val :=
    congrArg Subtype.val (DFunLike.congr_fun hr w)
  let f := l.comp r
  have hF (w : ↥(LinearMap.range s.J)) : ‖f w‖ ≤ C * ‖w‖ := by
    have hw := h (r w)
    rw [hi] at hw
    exact hw
  obtain ⟨g,hg,he⟩ := exists_extension_norm_eq (LinearMap.range s.J) (f.mkContinuous C hF)
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective g
  refine ⟨x,?_,fun a => ?_⟩
  · rw [← (InnerProductSpace.toDual ℂ E).norm_map x,he]
    exact f.mkContinuous_norm_le hc hF
  · have hm : ⟪x,s.J a⟫_ℂ = l (r (s.J.rangeRestrict a)) := hg (s.J.rangeRestrict a)
    rw [hm,←sub_eq_zero,←map_sub]
    have hb := h (r (s.J.rangeRestrict a)-a)
    rw [map_sub s.J,hi,show (s.J.rangeRestrict a).val = s.J a from rfl,
      sub_self,norm_zero,mul_zero] at hb
    exact norm_le_zero_iff.mp hb

/-- The form is written linear in the second argument. -/
structure Realizes (B : D → D → ℂ) (T : ↥(LinearMap.range s.J) →ₗ[ℂ] E) : Prop where
  value : ∀ a b, ⟪T (s.J.rangeRestrict a),s.J b⟫_ℂ = B a b
  symm : ∀ x y, ⟪T x,y.val⟫_ℂ = ⟪x.val,T y⟫_ℂ

theorem realize [CompleteSpace E] (L : D → D →ₗ[ℂ] ℂ)
    (hs : ∀ a b, L a b = conj (L b a))
    (hb : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖L a b‖ ≤ C * ‖s.J b‖) :
    ∃ T : ↥(LinearMap.range s.J) →ₗ[ℂ] E, s.Realizes (fun a b => L a b) T := by
  have he (a : D) : ∃ x : E, ∀ b, ⟪x,s.J b⟫_ℂ = L a b := by
    obtain ⟨_,h₁,h₂⟩ := hb a
    obtain ⟨x,_,hx⟩ := s.represent h₁ h₂
    exact ⟨x,hx⟩
  choose w hw using he
  have hi (a b : D) : L a b = ⟪s.J a,w b⟫_ℂ := by rw [hs,←hw,inner_conj_symm]
  have hh (x : ↥(LinearMap.range s.J)) : ∃ y : E, ∀ b, ⟪y,s.J b⟫_ℂ = ⟪x.val,w b⟫_ℂ := by
    obtain ⟨a,ha⟩ := x.property
    exact ⟨w a,fun b => by rw [hw,hi,ha]⟩
  choose t ht using hh
  let T : ↥(LinearMap.range s.J) →ₗ[ℂ] E :=
    { toFun := t
      map_add' := fun x y => s.ext fun b => by
        rw [ht,Submodule.coe_add,inner_add_left,inner_add_left,ht,ht]
      map_smul' := fun c x => s.ext fun b => by
        rw [ht,Submodule.coe_smul,inner_smul_left,RingHom.id_apply,inner_smul_left,ht] }
  have ha (a : D) : T (s.J.rangeRestrict a) = w a :=
    s.ext fun b => (ht _ b).trans ((hi a b).symm.trans (hw a b).symm)
  refine ⟨T,fun a b => by rw [ha,hw],?_⟩
  intro x y
  obtain ⟨a,h⟩ := (LinearMap.range_eq_top.mp s.J.range_rangeRestrict) y
  rw [←h,ha]
  exact ht x a

theorem Realizes.unique {B : D → D → ℂ} {T U : ↥(LinearMap.range s.J) →ₗ[ℂ] E}
    (h : s.Realizes B T) (k : s.Realizes B U) : T = U := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (LinearMap.range_eq_top.mp s.J.range_rangeRestrict) x
  exact s.ext fun b => by rw [h.value,k.value]

/-- On the closure of the graph the second coordinate is still unique. -/
theorem Realizes.closable {B : D → D → ℂ} {T : ↥(LinearMap.range s.J) →ₗ[ℂ] E}
    (h : s.Realizes B T) {x y z : E}
    (hy : (x,y) ∈ closure (Set.range (fun u : ↥(LinearMap.range s.J) => (u.val,T u))))
    (hz : (x,z) ∈ closure (Set.range (fun u : ↥(LinearMap.range s.J) => (u.val,T u)))) :
    y = z := by
  apply s.ext
  intro a
  let v := s.J.rangeRestrict a
  let A := {p : E × E | ⟪p.2,s.J a⟫_ℂ = ⟪p.1,T v⟫_ℂ}
  have hc : IsClosed A := isClosed_eq
    (Continuous.inner continuous_snd continuous_const)
    (Continuous.inner continuous_fst continuous_const)
  have hs : Set.range (fun u : ↥(LinearMap.range s.J) => (u.val,T u)) ⊆ A := by
    rintro _ ⟨u,rfl⟩
    exact h.symm u v
  have h₁ : ⟪y,s.J a⟫_ℂ = ⟪x,T v⟫_ℂ := closure_minimal hs hc hy
  have h₂ : ⟪z,s.J a⟫_ℂ = ⟪x,T v⟫_ℂ := closure_minimal hs hc hz
  exact h₁.trans h₂.symm

end Tests
#print axioms Tests.represent
#print axioms Tests.realize
#print axioms Tests.Realizes.closable
end ADM.GraphKinematics
