import ModularTime.BandAttainment
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


abbrev Range := Icc (0:ℝ) 1
abbrev TestFn := C(↥Range, ℝ)
def line : TestFn := ContinuousMap.restrict Range (.id ℝ)

/-- Continuous real functions on the interval, evaluated on a positive
self-adjoint contraction. -/
structure Eval (H : E →L[ℂ] E) where
  val : TestFn →⋆ₐ[ℝ] (E →L[ℂ] E)
  coord : val line = H
  cont : Continuous val

variable {H : E →L[ℂ] E}

def calculus [Nontrivial E] (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ)
    (y : ∀ v, 0 ≤ (⟪v,H v⟫_ℂ).re) (z : ∀ v, ‖H v‖ ≤ ‖v‖) : Eval H := by
  have b : H.IsPositive :=
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr s,by
      intro v
      change 0 ≤ RCLike.re ⟪H v,v⟫_ℂ
      rw [s,RCLike.re_to_complex]
      exact y v⟩
  have l : ‖H‖ ≤ 1 := H.opNorm_le_bound zero_le_one (fun v => by rw [one_mul]; exact z v)
  have g : spectrum ℝ H ⊆ Range := fun x e =>
    ⟨SpectrumRestricts.nnreal_iff.mp b.spectrumRestricts x e,
      (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem e).trans l)⟩
  exact ⟨cfcHomSuperset b.1 g,cfcHomSuperset_id b.1 g,cfcHomSuperset_continuous b.1 g⟩

namespace Eval

variable (F : Eval H)

theorem sym (f : TestFn) (v w : E) : ⟪F.val f v,w⟫_ℂ = ⟪v,F.val f w⟫_ℂ := by
  have h : IsSelfAdjoint (F.val f) := by
    rw [IsSelfAdjoint,← map_star,star_trivial]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h v w

theorem real (f : TestFn) (v : E) :
    (((⟪v,F.val f v⟫_ℂ).re : ℝ) : ℂ) = ⟪v,F.val f v⟫_ℂ := by
  have h : conj ⟪v,F.val f v⟫_ℂ = ⟪v,F.val f v⟫_ℂ := by rw [inner_conj_symm,F.sym]
  exact RCLike.conj_eq_iff_re.mp h

theorem nonneg {f : TestFn} (h : 0 ≤ f) (v : E) : 0 ≤ (⟪v,F.val f v⟫_ℂ).re := by
  have y : 0 ≤ F.val f := by simpa only [map_zero] using (OrderHomClass.mono F.val) h
  exact ((F.val f).nonneg_iff_isPositive.mp y).re_inner_nonneg_right v

def run (v : E) : TestFn →L[ℝ] E where
  toFun f := F.val f v
  map_add' f g := by rw [map_add,ContinuousLinearMap.add_apply]
  map_smul' r f := by rw [map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply]
  cont := F.cont.clm_apply continuous_const

theorem run_mul (v : E) (f : TestFn) : F.run v (line*f) = H (F.run v f) := by
  change F.val (line*f) v = H (F.val f v)
  rw [map_mul,F.coord]
  rfl

end Eval

end Band
end ModularTime.Alarm

