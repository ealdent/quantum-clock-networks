import SliceMultiLocalWitness

/-! # Local commuting extensions on the initial component of distinct vacuum histories -/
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
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
variable {s c a p₁ T₁ ε₁ p₂ T₂ ε₂ t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ₁ γ₂ : ℝ → Quantum.TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}
  {b : Gauge u} {i₀ : Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Q L D : Op E} {h : ℝ}

theorem idem_near (hd : Distinct.Separated q₁ q₂) (hh : h ≠ 0)
    (hs : ∀ R, Connected (chart (vacuum q₁ q₂ b) i₀) site (horizontal 0) R →
      Silent (vacuum q₁ q₂ b) i₀ site R h D) : D*D = D := by
  by_contra hn
  have ht := lt_min q₁.duration q₂.duration
  obtain ⟨v,hv⟩ := Binary.unsharp_vector D (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨_,_,hc,_,hw⟩ :=
    (vacuum_witness q₁ q₂ b i₀ D hd hh hv ht.ne' (abs_of_pos ht).le).exists
  exact Silent.impossible (hs _ hc) hw

def Extension (F : Bool → Frame) (i₀ : Bool) (Q L : Op E) (h : ℝ) : Prop :=
  ∃ Ω : Module.End ℂ ↥(domain (chart F i₀) site E),
    ByValue (chart F i₀) site (horizontal 0) Ω ∧
    Initial (chart F i₀) site (horizontal 0) Ω L ∧
    Intertwines F i₀ (weights Q) h Ω

theorem extension_iff (hd : Distinct.Separated q₁ q₂) (hh : h ≠ 0) (hq : Q*Q = Q) :
    Extension (vacuum q₁ q₂ b) i₀ Q L h ↔ Commute L Q := by
  constructor
  · rintro ⟨Ω,hv,hi,ho⟩
    have h₁ := idem_near (b:=b) (i₀:=i₀) hd hh (D:=L*Q-Q*L)
      (fun _ hc => ho.silent hq hh hv hi hc)
    have h₂ := idem_near (b:=b) (i₀:=i₀) hd hh (D:=-(L*Q-Q*L))
      (fun _ hc => Silent.neg (ho.silent hq hh hv hi hc))
    rw [neg_mul_neg,h₁] at h₂
    apply sub_eq_zero.mp
    apply ContinuousLinearMap.ext
    intro v
    let D := L*Q-Q*L
    have he : D v = -(D v) := DFunLike.congr_fun h₂ v
    have hz : (2:ℂ) • D v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  intro hl
  refine ⟨post _ _ L,fun _ _ _ _ he => congrArg L he,fun _ => rfl,?_⟩
  intro N B hn hb
  apply gen_commute
  rintro (_|_)
  · exact hl
  exact (Commute.one_right _).sub_right hl
#print axioms idem_near
#print axioms extension_iff

end Multi

end ADM.Slice
