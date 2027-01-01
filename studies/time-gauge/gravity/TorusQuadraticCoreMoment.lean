import TorusQuadraticCoreClip

/-! The norm price of dropping a clip can be controlled on particle-capped
inputs, even when the testing vector has no number bound at all. -/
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

open AntiWick.Infinite (resolution_sq)

theorem cap_power (hy : ParticleCap y n) (i : AllMode) (d : ℕ) :
    ∃ v : Space, ParticleCap v (n+d) ∧ ‖v‖^2 ≤ ((n:ℝ)+d)^d * ‖y‖^2 ∧
      ∀ᵐ z ∂law AllMode, analyze AllMode v z = conj (z i)^d * analyze AllMode y z := by
  induction d with
  | zero =>
    refine ⟨y,hy,?_,?_⟩
    · simp
    filter_upwards with z
    simp
  | succ d ih =>
    obtain ⟨v,hv,hb,he⟩ := ih
    obtain ⟨v',hv',hb',he'⟩ := raise_cap hv i
    refine ⟨v',hv',hb'.trans ?_,?_⟩
    · simp only [Nat.cast_add,Nat.cast_succ,← add_assoc]
      rw [pow_succ' ((n:ℝ)+d+1) d,mul_assoc _ (_^d)]
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (le_add_of_nonneg_right zero_le_one) _) (sq_nonneg _)
    filter_upwards [he,he'] with z hz hz'
    rw [hz',hz,pow_succ',mul_assoc]

theorem overlap_bound (x y : Space) :
    (∫ z, ‖overlap x y z‖ ∂law AllMode) ≤ ‖x‖ * ‖y‖ := by
  have hg (v : Space) :
      MemLp (fun z => ‖analyze AllMode v z‖) (ENNReal.ofReal 2) (law AllMode) := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp _).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) (hg x) (hg y)
  simpa only [overlap,norm_mul,Complex.norm_conj,Real.rpow_two,← Real.sqrt_eq_rpow,
    resolution_sq,Real.sqrt_sq (norm_nonneg _)] using h

theorem test_four (x : Space) (hy : ParticleCap y n) (i : AllMode) :
    Integrable (fun z => ‖z i‖^4 * ‖overlap x y z‖) (law AllMode) ∧
    (∫ z, ‖z i‖^4 * ‖overlap x y z‖ ∂law AllMode) ≤
      ((n:ℝ)+4)^2 * ‖x‖ * ‖y‖ := by
  obtain ⟨v,_,hb,he⟩ := cap_power hy i 4
  have hh : (fun z => ‖overlap x v z‖) =ᵐ[law AllMode]
      (fun z => ‖z i‖^4 * ‖overlap x y z‖) := by
    filter_upwards [he] with z hz
    simp only [overlap,hz,norm_mul,norm_pow,Complex.norm_conj]
    ring
  have hv : ‖v‖ ≤ ((n:ℝ)+4)^2 * ‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul]
    norm_num at hb ⊢
    exact hb
  refine ⟨(overlap_int x v).norm.congr hh,?_⟩
  rw [integral_congr_ae hh.symm]
  refine (overlap_bound x v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq ?_)
  ring

theorem test_pair (x : Space) (hy : ParticleCap y n) (i : Site) :
    Integrable (fun z => fourthPair i z * ‖overlap x y z‖) (law AllMode) ∧
    (∫ z, fourthPair i z * ‖overlap x y z‖ ∂law AllMode) ≤
      2 * (((n:ℝ)+4)^2 * ‖x‖ * ‖y‖) := by
  obtain ⟨hl,hl'⟩ := test_four x hy (Pair.left i)
  obtain ⟨hr,hr'⟩ := test_four x hy (Pair.right i)
  simp only [fourthPair,add_mul]
  refine ⟨hl.add'' hr,?_⟩
  rw [integral_add hl hr,two_mul]
  exact add_le_add hl' hr'

#print axioms cap_power
#print axioms test_pair
end ADM.Quantum.Osgood.Quadratic
