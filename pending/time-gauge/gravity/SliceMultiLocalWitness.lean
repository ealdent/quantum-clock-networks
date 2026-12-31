import SliceMultiLocalGerm

/-! # A mixing operator must fail on the same connected test patch -/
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {Q D : Op E} {h : ℝ} {A R : Surface}
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {Ω : Module.End ℂ ↥(domain (chart F i₀) S E)} {L : Op E}

def Silent (F : Bool → Frame) (i₀ : Bool) (S : Finset X) (R : Surface) (h : ℝ) (D : Op E) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B)
    (Φ : ↥(domain (chart F i₀) S E)), D ((contrast F i₀ E h hn hb Φ).val R) = 0

theorem silent_at (F : Bool → Frame) (i₀ : Bool) (Q L : Op E)
    (h : ℝ) (R : Surface) (hn : Regular S ℝ N) (hb : Regular S X B)
    (Φ : ↥(domain (chart F i₀) S E))
    (he : let J := gen F i₀ (weights Q) h hn hb
          let K : Module.End ℂ ↥(domain (chart F i₀) S E) := post (chart F i₀) S L
          ((K*J-J*K) Φ).val R = 0) :
    (L*Q-Q*L) ((contrast F i₀ E h hn hb Φ).val R) = 0 := by
  let Z : Module.End ℂ ↥(domain (chart F i₀) S E) → E := fun W => (W Φ).val R
  exact (congrArg Z (cross F i₀ Q L h hn hb)).symm.trans he

theorem Intertwines.silent (ho : Intertwines F i₀ (weights Q) h Ω) (hq : Q*Q=Q)
    (hh : h ≠ 0) (hloc : ByValue (chart F i₀) S A Ω) (hl : Initial (chart F i₀) S A Ω L)
    (hr : Connected (chart F i₀) S A R) :
    Silent F i₀ S R h (L*Q-Q*L) := by
  intro N B hn hb Φ
  have hp : ∀ i j, weights Q i * weights Q j = if i = j then weights Q i else 0 := by
    rintro (_|_) (_|_) <;> simp [weights,mul_sub,sub_mul,hq]
  have ht : ∑ i, weights Q i = 1 := by simp [weights]
  exact silent_at F i₀ Q L h R hn hb Φ (ho.force hh hp ht hloc hl hr hn hb Φ)

theorem Silent.neg (hs : Silent F i₀ S R h D) : Silent F i₀ S R h (-D) := by
  intro N B hn hb Φ
  rw [ContinuousLinearMap.neg_apply,hs hn hb Φ,neg_zero]

theorem Silent.zero (hs : Silent F i₀ S R h D)
    (hn : Regular S ℝ N) (hb : Regular S X B) (hm : Regular S ℝ M) (hc : Regular S X C)
    (Φ : ↥(domain (chart F i₀) S E)) :
    (anomaly F i₀ D h hn hb hm hc Φ).val R = 0 := by
  rw [factor]
  simp only [LinearMap.neg_apply,Submodule.coe_neg,Pi.neg_apply,Module.End.mul_apply,
    LinearMap.sub_apply,post_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    Submodule.coe_sub,Pi.sub_apply,map_sub,hs hn hb,hs hm hc,map_zero,sub_zero,neg_zero]

theorem Silent.impossible {z : Jet} (hs : Silent F i₀ site (Binary.inclined z) h D)
    {v : E} {i : Fin 3} (hw : Witness F i₀ D h v z i) : False := by
  obtain ⟨m,he⟩ := hw
  exact he (hs.zero _ _ _ _ _)
#print axioms silent_at
#print axioms Intertwines.silent
#print axioms Silent.neg
#print axioms Silent.zero
#print axioms Silent.impossible

end Multi

end ADM.Slice
