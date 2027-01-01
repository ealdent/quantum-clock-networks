import SliceLocalSlopeStill

/-! # Actual commutator on a centered test agreeing on the two normals -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}

private theorem twice (hg : Good (Multi.chart F i₀) site R) (p : Bool → Op E) (h : ℝ)
    (he : ∀ A, Good (Multi.chart F i₀) site A → Φ.val A = (2:ℂ) • Ψ.val A) :
    (oneGen F i₀ p h Φ).val R = (2:ℂ) • (oneGen F i₀ p h Ψ).val R := by
  rw [one_congr (Φ:=Φ) (Ψ:=(2:ℂ) • Ψ) hg p h he,map_smul]
  rfl

/-- It suffices that the weight applied to the tested vector be continuous
with respect to slope at fixed event. No regularity of B is needed. -/
theorem Acts.freeze_vector (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hm : m ((F false).n (jet R 0)) = m ((F true).n (jet R 0))) (v : E)
    (hq : ContinuousAt (fun M : J => Q (R 0,M) v) (jet R 0).2) :
    let Φ := centered F i₀ R m v
    let J := oneGen F i₀ (weights (Q (jet R 0))) h
    let M := pulseGen F i₀ (weights (Q (jet R 0))) h k
    ((K*L - L*K) Φ).val R = ((J*M - M*J) Φ).val R := by
  intro Φ J M
  let p := weights (Q (jet R 0))
  have hp : ∀ A, Fixed Φ A := centered_fixed F i₀ R m v
  have h₁ : ∀ A, Good (Multi.chart F i₀) site A → (L Φ).val A = (2:ℂ) • (K Φ).val A :=
    fun A hA => ha.on_event hA (hp A)
  have h₂ : ∀ A, Good (Multi.chart F i₀) site A → (M Φ).val A = (2:ℂ) • (J Φ).val A :=
    fun A hA => (hp A).pulse hA p h k
  have h₃ : (M (K Φ - J Φ)).val R = (2:ℂ) • (J (K Φ - J Φ)).val R :=
    (ha.still hg hm v hq).pulse hg p h k
  simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,smul_sub] at h₃
  have he₁ : (J (L Φ)).val R = (2:ℂ) • (J (K Φ)).val R := twice hg p h h₁
  have he₂ : (J (M Φ)).val R = (2:ℂ) • (J (J Φ)).val R := twice hg p h h₂
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply]
  rw [ha.unit (L Φ) R hg,ha.pulse (K Φ) R hg,h₁ R hg,map_smul,add_sub_add_right_eq_sub]
  change (J (L Φ)).val R - (M (K Φ)).val R = _
  rw [he₁,he₂,eq_add_of_sub_eq h₃]
  abel

theorem Acts.freeze (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hq : ContinuousAt Q (jet R 0))
    (hm : m ((F false).n (jet R 0)) = m ((F true).n (jet R 0))) (v : E) :
    let Φ := centered F i₀ R m v
    let J := oneGen F i₀ (weights (Q (jet R 0))) h
    let M := pulseGen F i₀ (weights (Q (jet R 0))) h k
    ((K*L - L*K) Φ).val R = ((J*M - M*J) Φ).val R := by
  apply ha.freeze_vector hg hm v
  exact (hq.comp (f:=fun M : J => (R 0,M))
    (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply continuousAt_const

/-- The actual defect has exactly the same sign, normalization, and
geometric response as the frozen binary anomaly. -/
theorem Acts.anomaly (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hq : ContinuousAt Q (jet R 0))
    (hm : m ((F false).n (jet R 0)) = m ((F true).n (jet R 0))) (v : E) :
    let Φ := centered F i₀ R m v
    let q := Q (jet R 0)
    ((K*L-L*K) Φ).val R - (Multi.raised F i₀ (weights q) h (regular_one site)
      (regular_zero site) (regular_pulse site (k,false)) (regular_zero site) Φ).val R =
      -((h:ℂ)^2 • ((m ((jet R 0).2 (response (F false) (F true) (jet R 0) (coord k))):ℂ)
        • (q-q*q) v)) := by
  have hf := ha.freeze hg hq hm v
  dsimp only at hf ⊢
  rw [hf]
  have ht := Multi.anomaly_probe F i₀ h (Q (jet R 0)) hg (x:=0) (by simp [site])
    (regular_pulse site (k,false)) m v
  rw [pulse_slope] at ht
  exact ht

#print axioms Acts.freeze_vector
#print axioms Acts.freeze
#print axioms Acts.anomaly
end ADM.Slice.Local.Slope
