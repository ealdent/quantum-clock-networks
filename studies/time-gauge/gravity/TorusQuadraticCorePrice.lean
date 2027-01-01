import TorusQuadraticCoreClip

/-! Coefficientwise hbar-uniform bound on the physical active symbol. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

open TorusAtlas.Clip (compress sqLength)
open Pair (positions momenta width)
open Noise (phasePoint)

def corePrice (s c a : ℝ) (i : Site) (t : ℝ) :=
  |-4/c| * (exp (s+t) * siteFreq i^2 / 4 * clipSlope a i (width s i)⁻¹ +
    exp (-3*(s+t)) * clipSlope a i (width s i))

theorem corePrice_nn (s c a : ℝ) (i : Site) (t : ℝ) : 0 ≤ corePrice s c a i t := by
  unfold corePrice clipSlope
  positivity

theorem active_site (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :
    (-exp (s+t)/c) * pairScore 0 (phasePoint β ρ w t z) i =
      Pair.quadratic c (s+t) i (sqLength (compress a i (positions β i z)))
        (sqLength (compress a i (momenta β i z))) := by
  rw [pairScore,Pair.pos_square,Pair.mom_square,Pair.quadratic,inertia,
    show (phasePoint β ρ w t z).1 = s+t by rfl,
    show exp (-3*(s+t)) = exp (s+t) * exp (-4*(s+t)) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

theorem site_error (hm : Pair.Matched s β) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Site) (t : ℝ) (z : Labels) :
    |(-exp (s+t)/c) * pairScore 0 (phasePoint β ρ w t z) i - β.hbar * reading s c i t z| ≤
      corePrice s c a i t * β.hbar^2 * fourthPair i z := by
  rw [active_site,reading,← Pair.matched_form hm,Pair.quadratic,Pair.quadratic,
    ← mul_sub,add_sub_add_comm,← mul_sub,← mul_sub,abs_mul]
  have hx : 0 ≤ exp (s+t) * siteFreq i^2 / 4 := by positivity
  rw [corePrice,mul_assoc |(-4:ℝ)/c|,mul_assoc |(-4:ℝ)/c|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_pos (Real.exp_pos _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pos_four hm w.pos i z) hx)
    (mul_le_mul_of_nonneg_left (mom_four hm w.pos i z) (Real.exp_pos _).le)).trans_eq ?_
  ring


theorem active_error (hm : Pair.Matched s β) (ρ : TorusQuantum.Width)
    (w : Window u a) (A : Finset Site) (t : ℝ) (z : Labels) :
    |(active β ρ w A 0 t).value z - β.hbar * bare s c A t z| ≤
      ∑ i ∈ A, corePrice s c a i t * β.hbar^2 * fourthPair i z := by
  rw [active_value,bare,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => site_error hm ρ w i t z)

theorem corePrice_bound (s c a : ℝ) (A : Finset Site) :
    ∃ C > (0:ℝ), ∀ t, |t| ≤ a → 2 * (∑ i ∈ A, corePrice s c a i t) ≤ C := by
  have h : Continuous (fun t => 2 * (∑ i ∈ A, corePrice s c a i t)) := by
    unfold corePrice
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|C|+1,by positivity,fun t ht => ?_⟩
  have he := hC t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at he
  exact (le_abs_self _).trans (he.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))

#print axioms active_error
#print axioms corePrice_bound
end ADM.Quantum.Osgood.Quadratic
