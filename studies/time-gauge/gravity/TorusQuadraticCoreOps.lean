import TorusQuadraticCoreBand

/-! The symmetric Hamiltonian cutoffs are continuous in operator norm.
The bound grows linearly in the maximum occupation. -/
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

theorem countPlus_sa (i : AllMode) (N : ℕ) : (countPlus i N).adjoint = countPlus i N := by
  change ((creation i N 0).adjoint.comp (creation i N 0)).adjoint = _
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem block_sa (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) :
    (block s c i N t).adjoint = block s c i N t := by
  simp only [block,map_add,map_smulₛₗ,Complex.conj_ofReal,countPlus_sa,
    ContinuousLinearMap.adjoint_adjoint]
  rw [add_comm (link i N).adjoint]

theorem core_sa (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) :
    (core s c A N t).adjoint = core s c A N t := by
  simp only [core,map_sum,block_sa]

theorem core_continuous (s c : ℝ) (A : Finset Site) (N : ℕ) :
    Continuous (core s c A N) := by
  unfold core block Pair.A Pair.B
  fun_prop

theorem countPlus_norm (i : AllMode) (N : ℕ) : ‖countPlus i N‖ ≤ (N:ℝ)+1 := by
  have ha : ‖(creation i N 0).adjoint‖ ≤ Real.sqrt ((N:ℝ)+1) :=
    (adjoint.norm_map _).le.trans (creation_norm _ _ _)
  unfold countPlus
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul ha (creation_norm _ _ _) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

theorem link_norm (i : Site) (N : ℕ) : ‖link i N‖ ≤ (N:ℝ)+1 := by
  unfold link
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (creation_norm _ _ _) (creation_norm _ _ _) (norm_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

def sizeAt (s c : ℝ) (i : Site) (t : ℝ) : ℝ :=
  2 * (|Pair.A (Pair.gain s c i) t| + |Pair.B (Pair.gain s c i) t|)

theorem block_norm (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) :
    ‖block s c i N t‖ ≤ sizeAt s c i t * ((N:ℝ)+1) := by
  unfold block
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have ha : ‖(link i N).adjoint‖ ≤ (N:ℝ)+1 :=
    (adjoint.norm_map _).le.trans (link_norm _ _)
  refine (add_le_add (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (countPlus_norm _ _) (countPlus_norm _ _))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (link_norm _ _) ha)) (abs_nonneg _))).trans_eq ?_
  unfold sizeAt
  ring

theorem core_bound (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) (t : ℝ), |t| ≤ a → ‖core s c A N t‖ ≤ C * ((N:ℝ)+1) := by
  have h : Continuous (fun t => ∑ i ∈ A, sizeAt s c i t) := by
    unfold sizeAt Pair.A Pair.B
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|C|+1,by positivity,fun N t ht => ?_⟩
  have he := hC t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at he
  unfold core
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => block_norm s c i N t).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (he.trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))) (by positivity)

#print axioms core_sa
#print axioms core_continuous
#print axioms core_bound
end ADM.Quantum.Osgood.Quadratic
