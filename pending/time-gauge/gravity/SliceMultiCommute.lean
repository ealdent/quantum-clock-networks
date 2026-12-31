import SliceMultiCommuteBase

/-! # Four lapse profiles force block preservation for distinct metrics -/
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

theorem kills.anomaly_eq {D : Op E} (hk : kills F i₀ h hn hb D) (hl : kills F i₀ h hm hc D) :
    anomaly F i₀ D h hn hb hm hc = 0 := by
  have hr := kills.twice _ _ _ _ _ hk
  have ht := kills.twice _ _ _ _ _ hl
  unfold kills at hr ht
  rw [factor]
  apply LinearMap.ext
  intro Ψ
  simp only [LinearMap.neg_apply,Module.End.mul_apply,LinearMap.sub_apply,map_sub]
  have he := LinearMap.congr_fun hr (contrast F i₀ E h hm hc Ψ)
  have hu := LinearMap.congr_fun ht (contrast F i₀ E h hn hb Ψ)
  simp only [Module.End.mul_apply,LinearMap.zero_apply] at he hu
  rw [he,hu,sub_zero,neg_zero]
  rfl

def invisible (D : Op E) : Prop :=
  kills F i₀ h (regular_one site) (regular_zero site) D ∧
    ∀ i : Fin 3, kills F i₀ h (regular_pulse site (i,false)) (regular_zero site) D

theorem invisible.idem {D : Op E} {z : Jet} (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0)
    (hk : invisible F i₀ h D) : D*D = D := by
  by_contra hne
  obtain ⟨i,hi⟩ := metric_failure F i₀ D hh (sub_ne_zero.mpr (Ne.symm hne)) hz hd
  apply hi
  exact sub_eq_zero.mp (kills.anomaly_eq _ _ _ _ _ _ _ hk.1 (hk.2 i))

theorem invisible.zero {D : Op E} {z : Jet} (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0)
    (hk : invisible F i₀ h D) : D = 0 := by
  have h₁ := invisible.idem F i₀ h hz hd hh hk
  have hn : invisible F i₀ h (-D) := ⟨kills.neg _ _ _ _ _ hk.1,fun i =>
    kills.neg _ _ _ _ _ (hk.2 i)⟩
  have h₂ := invisible.idem F i₀ h hz hd hh hn
  rw [neg_mul_neg,h₁] at h₂
  apply ContinuousLinearMap.ext
  intro v
  have he : D v = -(D v) := DFunLike.congr_fun h₂ v
  have ho : (2:ℂ) • D v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp ho).resolve_left (by norm_num)

def tested : Prop :=
  let R : Module.End ℂ ↥(domain (chart F i₀) site E) := post (chart F i₀) site L
  Commute R (gen F i₀ (weights Q) h (regular_one site) (regular_zero site)) ∧
    ∀ i : Fin 3, Commute R
      (gen F i₀ (weights Q) h (regular_pulse site (i,false)) (regular_zero site))

theorem tested_iff {z : Jet} (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0) :
    tested F i₀ Q L h ↔ Commute L Q := by
  constructor
  · intro hx
    apply sub_eq_zero.mp
    exact invisible.zero F i₀ h hz hd hh ⟨(commutes_iff_kills _ _ _ _ _ _ _).mp hx.1,
      fun i => (commutes_iff_kills _ _ _ _ _ _ _).mp (hx.2 i)⟩
  · intro hl
    have hw : ∀ i, Commute L (weights Q i) := by
      rintro (_|_)
      · exact hl
      exact (Commute.one_right _).sub_right hl
    exact ⟨gen_commute _ _ _ _ _ hw,fun _ => gen_commute _ _ _ _ _ hw⟩
#print axioms kills.anomaly_eq
#print axioms invisible.idem
#print axioms invisible.zero
#print axioms tested_iff

end Multi

end ADM.Slice
