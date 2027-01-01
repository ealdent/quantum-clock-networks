import SliceLocalWeightBase

/-! # Freezing the two normal generators at a marked event -/
noncomputable section
namespace ADM.Slice.LocalWeight
open Pair Filter
open Sample.Binary (site inclined probe)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {R : Surface} {h : ℝ} {P : V → ι → Op E}
  {B : V → Op E} {k : Fin 3}

variable {K L : Module.End ℂ (Dom F i₀ E)} {Φ Ψ : Dom F i₀ E}

private theorem twice (hg : Good (Multi.chart F i₀) site R) (p : ι → Op E) (h : ℝ)
    (he : ∀ A, Good (Multi.chart F i₀) site A → Φ.val A = (2:ℂ) • Ψ.val A) :
    (oneGen F i₀ p h Φ).val R = (2:ℂ) • (oneGen F i₀ p h Ψ).val R := by
  rw [one_congr (Φ:=Φ) (Ψ:=(2:ℂ) • Ψ) hg p h he, map_smul]
  rfl

/-- On every section depending only on the marked event, both
generators have the same ratio as the lapses at the marked point. -/
theorem Acts.on_event (ha : Acts F i₀ h P B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hp : Fixed Φ R) :
    (L Φ).val R = (2:ℂ) • (K Φ).val R := by
  rw [ha.pulse Φ R hg, hp.pulse hg, ha.unit Φ R hg, smul_add]

/-- The difference between the variable and frozen unit generators,
on this input, is constant over the event fiber through R. No derivative
of a weight or of the local correction enters this statement. -/
theorem Acts.fixed_sub (ha : Acts F i₀ h P B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hp : Fixed Φ R) :
    Fixed (K Φ - oneGen F i₀ (P (R 0)) h Φ) R := by
  intro A hA he
  simp only [Submodule.coe_sub, Pi.sub_apply, ha.unit Φ A hA, ha.unit Φ R hg,
    he, hp A hA he, add_sub_cancel_left]

/-- The full ordered commutator on an arbitrary event-only test equals
its frozen, uncorrected evaluation. This holds at every good surface,
without any restrictions on the operators off the patch. -/
theorem Acts.freeze_value (ha : Acts F i₀ h P B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hp : ∀ A, Good (Multi.chart F i₀) site A → Fixed Φ A) :
    let J := oneGen F i₀ (P (R 0)) h
    let M := pulseGen F i₀ (P (R 0)) h k
    ((K*L - L*K) Φ).val R = ((J*M - M*J) Φ).val R := by
  intro J M
  have h₁ : ∀ A, Good (Multi.chart F i₀) site A → (L Φ).val A = (2:ℂ) • (K Φ).val A :=
    fun A hA => ha.on_event hA (hp A hA)
  have h₂ : ∀ A, Good (Multi.chart F i₀) site A → (M Φ).val A = (2:ℂ) • (J Φ).val A :=
    fun A hA => (hp A hA).pulse hA (P (R 0)) h k
  have h₃ : (M (K Φ - J Φ)).val R = (2:ℂ) • (J (K Φ - J Φ)).val R :=
    (ha.fixed_sub hg (hp R hg)).pulse hg (P (R 0)) h k
  simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,smul_sub] at h₃
  have he₁ : (J (L Φ)).val R = (2:ℂ) • (J (K Φ)).val R := twice hg (P (R 0)) h h₁
  have he₂ : (J (M Φ)).val R = (2:ℂ) • (J (J Φ)).val R := twice hg (P (R 0)) h h₂
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply]
  rw [ha.unit (L Φ) R hg, ha.pulse (K Φ) R hg, h₁ R hg, map_smul, add_sub_add_right_eq_sub]
  change (J (L Φ)).val R - (M (K Φ)).val R = _
  rw [he₁, he₂]
  rw [eq_add_of_sub_eq h₃]
  abel

/-- In particular the original centered coordinates test the very
same ordered mixed geometry as the constant-coefficient calculation. -/
theorem Acts.freeze (ha : Acts F i₀ h P B k K L) (hg : Good (Multi.chart F i₀) site R)
    (m : V →L[ℝ] ℝ) (v : E) :
    let Φ := probe (Multi.chart F i₀) R (S:=site) (x:=0) (by simp [site]) m v
    let J := oneGen F i₀ (P (R 0)) h
    let M := pulseGen F i₀ (P (R 0)) h k
    ((K*L - L*K) Φ).val R = ((J*M - M*J) Φ).val R := by
  intro Φ
  apply ha.freeze_value (Φ:=Φ) hg
  intro A _ C _ hc
  change reading R 0 m C • v = reading R 0 m A • v
  simp only [reading,hc]

#print axioms Acts.on_event
#print axioms Acts.fixed_sub
#print axioms Acts.freeze_value
#print axioms Acts.freeze
end ADM.Slice.LocalWeight
