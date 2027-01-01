import SliceMultiVacuum
import SliceMultiPhysical

/-! # The fiber commutator and the geometric contrast -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : Bool → Frame) (i₀ : Bool) (Q L : Op E) (h : ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

theorem cross :
    let R : Module.End ℂ ↥(domain (chart F i₀) S E) := post (chart F i₀) S L
    let G := gen F i₀ (weights Q) h hn hb
    R*G - G*R = (post (chart F i₀) S (L*Q-Q*L) :
      Module.End ℂ ↥(domain (chart F i₀) S E)) * contrast F i₀ E h hn hb := by
  dsimp only
  apply LinearMap.ext
  intro Ψ
  simp only [LinearMap.sub_apply,Module.End.mul_apply,gen_apply,map_sum,contrast,branch,
    ← post_generator]
  apply Subtype.ext
  funext R
  simp only [Submodule.coe_sub,Pi.sub_apply,post_apply,Submodule.coe_add,Pi.add_apply,
    Fintype.sum_bool,weights,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub]
  abel

def kills (D : Op E) : Prop :=
  (post (chart F i₀) S D : Module.End ℂ ↥(domain (chart F i₀) S E)) *
    contrast F i₀ E h hn hb = 0

theorem commutes_iff_kills :
    Commute (post (chart F i₀) S L : Module.End ℂ ↥(domain (chart F i₀) S E))
      (gen F i₀ (weights Q) h hn hb) ↔ kills F i₀ h hn hb (L*Q-Q*L) := by
  rw [kills,← cross]
  exact ⟨fun hc => sub_eq_zero.mpr hc.eq,fun he => sub_eq_zero.mp he⟩

theorem kills.neg {D : Op E} (hk : kills F i₀ h hn hb D) : kills F i₀ h hn hb (-D) := by
  apply LinearMap.ext
  intro Ψ
  exact (congrArg Neg.neg (LinearMap.congr_fun (show _ = 0 from hk) Ψ)).trans neg_zero

theorem kills.twice {D : Op E} (hk : kills F i₀ h hn hb D) :
    kills F i₀ h hn hb (D-D*D) := by
  apply LinearMap.ext
  intro Ψ
  have he := LinearMap.congr_fun (show _ = 0 from hk) Ψ
  let R := post (chart F i₀) S D
  let v := contrast F i₀ E h hn hb Ψ
  change R v = 0 at he
  change R v - R (R v) = 0
  rw [he,map_zero,sub_zero]
#print axioms cross
#print axioms commutes_iff_kills
#print axioms kills.neg
#print axioms kills.twice

end Multi

end ADM.Slice
