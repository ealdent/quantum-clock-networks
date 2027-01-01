import SliceHardyBase

/-! Restriction of the strongly continuous translation group to positive frequencies. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Shift
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

theorem U_mem (t : ℝ) {ψ : H} (hψ : ψ ∈ positive) : U t ψ ∈ positive := by
  rw [mem_iff,fourier_U]
  filter_upwards [(mem_iff ψ).mp hψ,Gowdy.Weyl.W_ae 0 (-t) (Gowdy.Weyl.fourier ψ)]
    with r hr hw h
  rw [hw,Gowdy.Weyl.action,sub_zero,hr h,mul_zero]

def flow (t : ℝ) : Pair.Op Space :=
  ((unitary t).comp positive.subtypeL).codRestrict positive (fun x => U_mem t x.property)

theorem intertwine (t : ℝ) (x : Space) : embed (flow t x) = U t (embed x) := rfl

theorem fourier_flow (t : ℝ) (x : Space) :
    ⇑(Gowdy.Weyl.fourier (embed (flow t x))) =ᵐ[volume]
      fun r => Gowdy.Weyl.phase (-t*r) * Gowdy.Weyl.fourier (embed x) r := by
  rw [intertwine,fourier_U]
  filter_upwards [Gowdy.Weyl.W_ae 0 (-t) (Gowdy.Weyl.fourier (embed x))] with r hr
  rw [hr,Gowdy.Weyl.action,zero_div,sub_zero]

theorem group : GroupLaw flow where
  joint := by
    apply Continuous.subtype_mk
    exact U_joint.comp (continuous_fst.prodMk (embed.continuous.comp continuous_snd))
  zero := ContinuousLinearMap.ext fun x => embed.injective (U_zero (embed x))
  add t s := ContinuousLinearMap.ext fun x => embed.injective (U_add t s (embed x))
  inner t x y := (U t).inner_map_map (embed x) (embed y)

#print axioms U_mem
#print axioms intertwine
#print axioms fourier_flow
#print axioms group

end ADM.Slice.Hardy
