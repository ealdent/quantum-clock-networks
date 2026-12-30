import NormalLocalPair
import NormalWaveShift

/-! # One nonzero lapse and local half-density measurements annihilate every pairing -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Algebraic
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def flowAt (N : R) (a : L) :=
  region.shift ((kernel N).act (region.momenta a))

theorem flowAt_X (N : R) (a : L) (z : Q) :
    (flowAt N a).X z = (kernel N).A z (region.mom z a) :=
  (kernel N).read z (region.momenta a)

theorem half_local (N f : R) : Within f (flowAt N (smearedHalf f)) := by
  intro s hs z
  rw [flowAt_X,scale_kernel]
  have e := stepVolume (smearedHalf_mom z f)
  unfold step at e
  rw [e]
  funext j
  rw [Contact.fieldMult_apply,Contact.fieldMult_apply,Pi.zero_apply]
  cases j with
  | none => simp only [pack,mul_zero]
  | some p =>
    change s * (N * (((-1/4:ℝ) • (f * halfWeight z)) * (g z).q p.1 p.2)) = 0
    rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_left_comm s N,
      ← mul_assoc s,← mul_assoc s,hs,zero_mul,zero_mul,mul_zero,smul_zero]

theorem local_flux_zero (u : Interaction) (r : ℝ) (N f : R) {p : Wave} (hp : Clear f p) :
    move (H u r N) (mult (smearedHalf f)) p = 0 := by
  rw [flux_at N _ _ (flowAt_X _ _),LinearMap.smul_apply,hp _ (half_local N f),smul_zero]

theorem half_translate (u : Interaction) (r : ℝ) (N f : R) :
    move (move (H u r N) (mult (smearedHalf f))) (mult (smearedHalf (N*f))) =
      ((2:ℂ) * (((-3/32:ℝ) * avg ((N*f)^2)):ℂ)) • (1 : Op Wave) := by
  have e : ∀ z, region.calculus.value z
      ((normal (Interaction.const 0) 0 N).N (smearedHalf f) (smearedHalf (N*f))) =
      ((-3/32:ℝ) * avg ((N*f)^2)) * region.calculus.value z (1:L) := by
    intro z
    rw [smearedHalf_gamma,pow_two]
    change _ = _ * avg (region.read z 1)
    rw [map_one,avg_one,mul_one]
  have g (X Y : Op Wave) : move X Y = Complex.I • br X Y := rfl
  rw [H_base,add_move,wave_move,add_zero,g (gravK N),smul_move,g,gravK_double,smul_smul,
    Complex.I_mul_I,wave_labels.same _ _ _ e,wave_labels.unit]
  module

/-- The Hamiltonian may be changed by any operator commuting with these
positions. There is no positivity or regularity condition on the form. -/
theorem single_lapse_form (F : Pairing) (u : Interaction) (r : ℝ) {N : R} (hn : N ≠ 0)
    (h : ∀ f, Paired F (move (H u r N) (mult (smearedHalf f)))) : F = 0 := by
  apply local_no_form F hn
  intro f hf
  refine ⟨_,_,h f,fun _ hp => local_flux_zero u r N f hp,_,?_,half_translate u r N f⟩
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hf.ne'))

theorem no_single_lapse_pair (F : Pairing) (u : Interaction) (r : ℝ) {N : R} (hn : N ≠ 0)
    (h : Paired F (H u r N)) (m : ∀ f, Paired F (mult (smearedHalf f))) : F = 0 :=
  single_lapse_form F u r hn (fun f => h.move (m f))

theorem no_single_lapse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {j : Wave →ₗ[ℂ] E} (u : Interaction) (r : ℝ) {N : R} (hn : N ≠ 0)
    (h : Sym j (H u r N)) (m : ∀ f, Sym j (mult (smearedHalf f))) : j = 0 :=
  pull_zero (no_single_lapse_pair (pull j) u r hn h m)
#print axioms flowAt_X
#print axioms half_local
#print axioms local_flux_zero
#print axioms half_translate
#print axioms single_lapse_form
#print axioms no_single_lapse_pair
#print axioms no_single_lapse
end ADM.Quantum.NormalField
