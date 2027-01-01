import SliceContinuousRealizationDirectAE

/-! # Actual action of the continuum generators on their common domain -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral
variable {b : Bundle} {A : Surface} {S : Finset X} {N M : X → ℝ} {B C : X → X}

theorem mark_full (b : Bundle) (a : V) (μ : V →L[ℝ] ℝ) (v : H) :
    mark a μ v ∈ full b site := by
  let ht := (Symbolic.const b site 1).coordinate (fun _ => a) (x:=0)
    (Finset.mem_singleton_self _) μ
  let z : ↥(bundleCore b site).D := ⟨ht.tensor v,ht.in_core v⟩
  refine ⟨z,?_⟩
  funext A
  apply Lp.ext
  filter_upwards [(bundleCore b site).rep_ae z A,Lp.coeFn_smul (μ (A 0 - a)) v] with r hr he
  change ((bundleCore b site).rep z).val A r = (μ (A 0 - a) • v) r
  rw [hr,he,Pi.smul_apply]
  change v r * ((μ (A 0) - μ a) • (1:ℂ)) = _
  rw [map_sub,← Complex.coe_smul,smul_eq_mul,mul_one,mul_comm,← Complex.coe_smul,smul_eq_mul]

variable (h : ℝ) {v : H} {p : C(Band b,ℝ)}

theorem gen_along (hn : Regular S ℝ N) (hb : Regular S X B)
    (Ψ : ↥(full b S)) (hg : Good b.patch S A)
    (hd : Along Ψ.val A (fun ξ => deform (frames b ξ) N B A) p v) :
    (Direct.gen b h hn hb Ψ).val A =
      (-Complex.I * (h:ℂ)) • (instrument b).avg p v := by
  obtain ⟨z,rfl⟩ := (bundleCore b S).rep_surjective Ψ
  have he := diagonal_ae (U:=fun ξ => deform (frames b ξ) N B) z hg
    (fun ξ => Bundle.point ξ.property hn hb) (fun T => continuous_delta hn hb T A) hd
  apply Lp.ext
  filter_upwards [Direct.gen_ae b h hn hb z A,he,
    Lp.coeFn_smul (-Complex.I * (h:ℂ)) ((instrument b).avg p v),
    readout_ae (index_cont b) p v] with r hr hd' hs hu
  rw [hr,hs,Pi.smul_apply]
  change _ = (-Complex.I * (h:ℂ)) • ((readout (index_cont b)).avg p v r)
  rw [hu,← hd']
  rfl

theorem raised_along (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C)
    (Ψ : ↥(full b S)) (hg : Good b.patch S A)
    (hd : Along Ψ.val A (fun ξ => compose (frames b ξ) N B M C A) p v) :
    (Direct.raised b h hn hb hm hc Ψ).val A =
      (h:ℂ)^2 • (instrument b).avg p v := by
  obtain ⟨z,rfl⟩ := (bundleCore b S).rep_surjective Ψ
  have he := diagonal_ae (U:=fun ξ => compose (frames b ξ) N B M C) z hg
    (fun ξ => raised_direction ξ hn hb hm hc) (fun T => continuous_raised hn hb hm hc T A) hd
  apply Lp.ext
  filter_upwards [Direct.raised_ae b h hn hb hm hc z A,he,
    Lp.coeFn_smul ((h:ℂ)^2) ((instrument b).avg p v),
    readout_ae (index_cont b) p v] with r hr hd' hs hu
  have hi : (Complex.I * (h:ℂ)) * (-Complex.I * (h:ℂ)) = (h:ℂ)^2 := by
    calc
      _ = -Complex.I^2 * (h:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hr,hs,Pi.smul_apply,smul_smul,hi]
  change _ = (h:ℂ)^2 • ((readout (index_cont b)).avg p v r)
  rw [hu,← hd']
  rfl

#print axioms mark_full
#print axioms gen_along
#print axioms raised_along
end Integral
end Realization
end ADM.Slice.ContinuousMeter
