import SliceEventsActionBase

/-! # Independent event readouts commute on disjoint periodic pulses -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout Along N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses probe probe_flat probe_swap inner_along periodic)
open LocalAction (LawAt Stays ClassData Flat)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E} {k : ℂ}


variable {Ψ : ↥𝒟} {v : E}

/-- Along an outer pulse the section is zero at the other site. Thus even
an arbitrary surface-dependent zero-order term in the inner action drops
out identically before differentiation. -/
theorem outer_along (H : SmoothFamily F) (hp : Pulses P Q x y) (ha : Endpoint.TwoSite.Fits F x y A)
    (hP : Stays U F A P) (hL : Rule U F D y x L k Q)
    (hv : Ψ.val = probe x y A μ ν v) :
    Along (L Ψ).val A (fun η => deform (F η) P 0 A)
      (N F μ (jet A x)) (k • (D (A y)).avg (N F ν (jet A y)) v) := by
  obtain ⟨B,hB⟩ := hL
  intro η
  have hd := (hasDerivAt_id' (0:ℝ)).smul_const
    (N F μ (jet A x) η • (k • (D (A y)).avg (N F ν (jet A y)) v))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [ha.near H η hp.smooth₁,hP η] with t ht hU
  have hz : Ψ.val (line A (deform (F η) P 0 A) t) = 0 := by
    rw [hv,probe,(hp.still _ _ _).eq_of_nhds,sub_self,map_zero,mul_zero,zero_smul]
  rw [hB Ψ _ hU ht.symm _ _ (inner_along H hp ha hv η t),
    (hp.still (F η) A t).eq_of_nhds,hz,map_zero,add_zero,
    H.N_apply _ ha.1.2,ContinuousLinearMap.map_smul_of_tower,smul_comm k,smul_smul]

/-- The two mixed partials are ordered products, with no commutation assumed. -/
theorem ordered (H : SmoothFamily F) (hp : Pulses P Q x y) (hU : A ∈ U)
    (ha : Endpoint.TwoSite.Fits F x y A) (hP : Stays U F A P)
    (hK : Rule U F D x y K k P)
    (hL : Rule U F D y x L k Q)
    (hv : Ψ.val = probe x y A μ ν v) :
    (K (L Ψ)).val A =
      (k*k) • (((D (A x)).avg (N F μ (jet A x)) * (D (A y)).avg (N F ν (jet A y))) v) := by
  have hz : (L Ψ).val A = 0 :=
    hL.flat Ψ A hU ha.symm (by simp [hv,probe]) (fun U => by rw [hv]; exact probe_flat _ _ _ _ _ _ _)
  obtain ⟨B,hB⟩ := hK
  rw [hB (L Ψ) A hU ha _ _ (outer_along H hp ha hP hL hv),hz,map_zero,add_zero,map_smul,smul_smul]
  rfl

/-- First-order closure alone forces commutation. The bracket rule need only
annihilate sections with zero value and zero first variations. -/
theorem commute_at (H : SmoothFamily F) (hp : Pulses P Q x y) (hU : A ∈ U)
    (ha : Endpoint.TwoSite.Fits F x y A) (hP : Stays U F A P)
    (hQ : Stays U F A Q) (hk : k ≠ 0)
    (hK : Rule U F D x y K k P)
    (hL : Rule U F D y x L k Q)
    (hf : Flat U F x y (K * L - L * K))
    (hs : ∀ v : E, probe x y A μ ν v ∈ 𝒟) :
    Commute ((D (A x)).avg (N F μ (jet A x))) ((D (A y)).avg (N F ν (jet A y))) := by
  change _ * _ = _ * _
  apply ContinuousLinearMap.ext
  intro v
  let Ψ : ↥𝒟 := ⟨_,hs v⟩
  have hr := hf Ψ A hU ha (by simp [Ψ,probe]) (fun U => probe_flat _ _ _ _ _ _ _)
  change (K (L Ψ)).val A - (L (K Ψ)).val A = 0 at hr
  have hv : Ψ.val = probe x y A μ ν v := rfl
  have hv' := hv.trans (probe_swap x y A μ ν v)
  have hs' : Endpoint.TwoSite.Fits F y x A := ha.symm
  rw [ordered H hp hU ha hP hK hL hv,
    ordered H hp.swap hU hs' hQ hL hK hv',←smul_sub] at hr
  exact sub_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left (mul_ne_zero hk hk))

theorem Closure.commute_at (a : Closure U F D h x y P Q 𝒟 K L)
    (H : SmoothFamily F) (hp : Pulses P Q x y) (hU : A ∈ U) (ha : Endpoint.TwoSite.Fits F x y A)
    (hP : Stays U F A P) (hQ : Stays U F A Q) (hh : h ≠ 0) (μ ν : V →L[ℝ] ℝ) :
    Commute ((D (A x)).avg (N F μ (jet A x))) ((D (A y)).avg (N F ν (jet A y))) :=
  Events.commute_at H hp hU ha hP hQ
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh))
    a.first a.second a.flat (a.products A hU ha μ ν)


theorem Paired.commute_at (r : Paired U F D h) (c : ClassData U F) (H : SmoothFamily F)
    (hh : h ≠ 0) (hA : A ∈ U) (hxy : SlopeSeparated x y) (μ ν : V →L[ℝ] ℝ) :
    Commute ((D (A x)).avg (N F μ (jet A x))) ((D (A y)).avg (N F ν (jet A y))) := by
  obtain ⟨P,Q,𝒟,K,L,hp,hP,hQ,α⟩ := r x y hxy
  have hg (z : X) : FitsAt F z A :=
    ⟨.of_forall fun _ => (c.smooth A hA).contDiffAt,c.common _ hA z⟩
  exact α.commute_at H hp hA ⟨hg x,hg y⟩ (c.varied _ hA _ hp.smooth₁ hP)
    (c.varied _ hA _ hp.smooth₂ hQ) hh μ ν

#print axioms outer_along
#print axioms ordered
#print axioms commute_at
#print axioms Closure.commute_at
#print axioms Paired.commute_at

end ADM.Slice.Events
