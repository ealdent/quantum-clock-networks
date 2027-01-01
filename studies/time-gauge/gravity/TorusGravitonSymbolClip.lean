import TorusGravitonSymbolAmplitude

/-! # Uniform error from replacing clipped coordinates by free standing coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
open TorusAtlas.Clip (normalize compress denormalize single)

def clipRate (s a c : ℝ) (i : Site) :=
  |(-4/c)| * (exp (s+a) * siteFreq i^2 / 4 + exp (-3*(s-a)))

theorem clipRate_nn (s a c : ℝ) (i : Site) : 0 ≤ clipRate s a c i := by
  unfold clipRate; positivity

theorem quadratic_error {q p q₀ p₀ : ℝ} (c s : ℝ) (i : Site)
    (ht : |t| ≤ a) (hq : |q-q₀| ≤ M) (hp : |p-p₀| ≤ M) :
    |quadratic c (s+t) i q p - quadratic c (s+t) i q₀ p₀| ≤ clipRate s a c i * M := by
  have hM := (abs_nonneg _).trans hq
  have h₁ : exp (s+t) * siteFreq i^2 / 4 ≤ exp (s+a) * siteFreq i^2 / 4 := by
    have := (abs_le.mp ht).2
    gcongr
  have h₂ : exp (-3*(s+t)) ≤ exp (-3*(s-a)) :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1])
  rw [show quadratic c (s+t) i q p - quadratic c (s+t) i q₀ p₀ =
      (-4/c) * (exp (s+t) * siteFreq i^2/4 * (q-q₀) + exp (-3*(s+t)) * (p-p₀)) by
        unfold quadratic; ring,abs_mul,clipRate,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ exp (s+t)*siteFreq i^2/4),
    abs_of_pos (Real.exp_pos _)]
  exact add_le_add (mul_le_mul h₁ hq (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ hp (abs_nonneg _) (by positivity))

def clipCost (s a c : ℝ) (i : Site) :=
  clipRate s a c i * (2/(a*envelope (idx i 0)))^((1:ℝ)/4) * multiplier s i ^ ((9:ℝ)/4)

theorem clipCost_nn (s c : ℝ) (ha : 0 < a) (i : Site) : 0 ≤ clipCost s a c i := by
  have := clipRate_nn s a c i
  have := multiplier_pos s i
  have := envelope_pos (idx i 0)
  unfold clipCost
  positivity

theorem clip_error (hm : Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (ht : |t| ≤ a) (z : Labels) :
    |oscillator c i (phasePoint β ρ w t z) -
      β.hbar * form (gain s c i) t (z (left i)) (z (right i))| ≤
      clipCost s a c i * (β.unit * peak i z) ^ ((9:ℝ)/4) := by
  obtain ⟨hq,hp⟩ := raw_radii hm i z
  have hm' := multiplier_pos s i
  have hβ := β.positive
  have hZ := peak_nn i z
  have ha := w.pos
  have he := envelope_pos (idx i 0)
  have h (v : Plane) (hv : radius v ≤ multiplier s i * (β.unit * peak i z)) :
      |sqLength (compress a i v) - sqLength v| ≤
      (2/(a*envelope (idx i 0)))^((1:ℝ)/4) *
        (multiplier s i * (β.unit * peak i z))^((9:ℝ)/4) :=
    (compress_error ha i v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (radius_nn v) hv (by norm_num)) (by positivity))
  rw [← matched_form hm c,oscillator,pos_square,mom_square]
  refine (quadratic_error c s i ht (h _ hq) (h _ hp)).trans_eq ?_
  rw [Real.mul_rpow hm'.le (by positivity),clipCost]
  ring

#print axioms quadratic_error
#print axioms clipCost_nn
#print axioms clip_error

end ADM.Quantum.Osgood.Pair
