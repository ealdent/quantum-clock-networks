import TorusOrbitBoundSoft

/-! # Uniform derivative bounds are stable under pairing -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {x y u₁ u₂ x' y' : ℝ}
open scoped ContDiff

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem op_pair (f : E →L[ℝ] X) (g : E →L[ℝ] Y) :
    ‖f.prod g‖ ≤ max ‖f‖ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.prod_apply,Prod.norm_def]
  exact max_le ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (norm_nonneg _))) ((g.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

def pairOp (E X Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ((E →L[ℝ] X) × (E →L[ℝ] Y)) →L[ℝ] E →L[ℝ] X × Y :=
  (ContinuousLinearMap.prodₗ ℝ).toLinearMap.mkContinuous 1
    (fun z => by rw [one_mul,Prod.norm_def]; exact op_pair z.1 z.2)

theorem JetCap.pair {f : E → X} {g : E → Y} (hf : JetCap univ f x 1)
    (hg : JetCap univ g y 1) : JetCap univ (fun z => (f z,g z)) (max x y) 1 := by
  let P := pairOp E X Y
  have hp : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun z => ?_
    rw [one_mul,Prod.norm_def]
    exact op_pair z.1 z.2
  have he : fderiv ℝ (fun z => (f z,g z)) =
      fun z => P (fderiv ℝ f z,fderiv ℝ g z) :=
    funext fun z => ((hf.diff (mem_univ z)).hasFDerivAt.prodMk
      (hg.diff (mem_univ z)).hasFDerivAt).fderiv
  refine ⟨hf.nonneg.trans (le_max_left _ _),zero_le_one,
    fun z hz => (hf.smooth z hz).prodMk (hg.smooth z hz),?_,?_⟩
  · intro z hz
    rw [he,mul_one]
    exact (op_pair _ _).trans (max_le_max
      (by simpa only [mul_one] using hf.first z hz) (by simpa only [mul_one] using hg.first z hz))
  · intro z hz
    have hV := (hf.diff₂ hz).hasFDerivAt.prodMk (hg.diff₂ hz).hasFDerivAt
    have h := (P.hasFDerivAt.comp z hV).fderiv
    rw [he,one_pow,mul_one]
    simp only [Function.comp_def] at h
    rw [h]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hp).trans ((op_pair _ _).trans ?_))
    exact max_le_max (by simpa only [one_pow,mul_one] using hf.second z hz)
      (by simpa only [one_pow,mul_one] using hg.second z hz)

#print axioms JetCap.pair
end ADM.Quantum.Osgood
