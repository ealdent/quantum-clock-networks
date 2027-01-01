import SliceMultiLocalBase

/-! # The first derivative of a section uses only the marked component -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi
open Pair Sample
open Sample.Binary (weights site)
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ} {A R : Surface}
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {Ω : Module.End ℂ ↥(domain (chart F i₀) S E)} {L : Op E}

theorem gen_congr (hn : Regular S ℝ N) (hb : Regular S X B)
    (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
    (hR : Connected (chart F i₀) S A R)
    {Φ Ψ : ↥(domain (chart F i₀) S E)}
    (he : ∀ Y, Connected (chart F i₀) S A Y → Φ.val Y = Ψ.val Y) :
    (gen F i₀ P h hn hb Φ).val R = (gen F i₀ P h hn hb Ψ).val R := by
  simp only [gen_apply,Submodule.coe_sum,Finset.sum_apply,post_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (P i) ?_
  change (-Complex.I*(h:ℂ)) • delta (chart F i₀) S (deform (F i) N B) Φ.val R =
    (-Complex.I*(h:ℂ)) • delta (chart F i₀) S (deform (F i) N B) Ψ.val R
  by_cases hg : Good (chart F i₀) S R
  · rw [delta_at hg,delta_at hg]
    apply congrArg (fun v : E => (-Complex.I*(h:ℂ)) • v)
    unfold vary
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hg.near_line ((point F i₀ i hn hb).regular hg)] with r hr
    exact he _ (.trans _ _ _ hR (.symm _ _ (.rel _ _ hr)))
  rw [delta_off hg,delta_off hg]

theorem Intertwines.force [DecidableEq ι] (ho : Intertwines F i₀ P h Ω)
    (hh : h ≠ 0) (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    (hloc : ByValue (chart F i₀) S A Ω) (hl : Initial (chart F i₀) S A Ω L)
    (hr : Connected (chart F i₀) S A R) (hn : Regular S ℝ N) (hb : Regular S X B)
    (Φ : ↥(domain (chart F i₀) S E)) :
    let J := gen F i₀ P h hn hb
    let K : Module.End ℂ ↥(domain (chart F i₀) S E) := post (chart F i₀) S L
    ((K*J-J*K) Φ).val R = 0 := by
  have hi := LinearMap.congr_fun (ho hn hb).eq Φ
  rw [Module.End.mul_apply,Module.End.mul_apply] at hi
  dsimp only
  rw [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,sub_eq_zero,
    Module.End.mul_apply,Module.End.mul_apply,post_apply,← ho.rigid hh hp ht hloc hl hr,hi]
  apply gen_congr hn hb F i₀ P h hr
  exact fun Y hY => ho.rigid hh hp ht hloc hl hY Φ
#print axioms gen_congr
#print axioms Intertwines.force

end Multi

end ADM.Slice
