import TorusQuadraticCoreBase

/-! Coefficient and coherent-transform formulas with all cutoff boundaries explicit. -/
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

theorem creation_cons (i : AllMode) (N d : ℕ) (x : Space) (μ : AllOcc) :
    creation i N d x (i ::ₘ μ) =
      if μ.card + d ≤ N then raised i x μ else 0 := by
  rw [← basis_left]
  have h := (innerSL ℂ (basis AllMode (i ::ₘ μ))).hasSum (creation_sum i N d x)
  refine h.unique ((hasSum_ite_eq μ _).congr_fun fun ν => ?_)
  simp only [innerSL_apply,inner_smul_right,orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    Multiset.cons_inj_right]
  by_cases he : μ = ν
  · subst ν; simp
  simp [he,Ne.symm he]

theorem creation_absent (i : AllMode) (N d : ℕ) (x : Space) (h : i ∉ μ) :
    creation i N d x μ = 0 := by
  rw [← basis_left]
  have hs := (innerSL ℂ (basis AllMode μ)).hasSum (creation_sum i N d x)
  refine hs.unique (hasSum_zero.congr_fun fun ν => ?_)
  have hne : μ ≠ i ::ₘ ν := by rintro rfl; simp at h
  simp only [innerSL_apply,inner_smul_right,orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    if_neg hne,mul_zero]

theorem creation_basis (i : AllMode) (N d : ℕ) (μ : AllOcc) :
    creation i N d (basis AllMode μ) = if μ.card + d ≤ N then
      (Real.sqrt ((μ.count i:ℝ)+1):ℂ) • basis AllMode (i ::ₘ μ) else 0 := by
  refine (creation_sum i N d _).unique ((hasSum_ite_eq μ _).congr_fun fun ν => ?_)
  simp only [raised,← basis_left ν (basis AllMode μ),
    orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  by_cases he : μ = ν
  · subst ν; simp
  simp [Ne.symm he]

theorem creation_adjoint (i : AllMode) (N d : ℕ) (x : Space) (μ : AllOcc) :
    (creation i N d).adjoint x μ = if μ.card + d ≤ N then
      (Real.sqrt ((μ.count i:ℝ)+1):ℂ) * x (i ::ₘ μ) else 0 := by
  rw [← basis_left,ContinuousLinearMap.adjoint_inner_right,creation_basis]
  split <;> simp only [inner_smul_left,Complex.conj_ofReal,basis_left,inner_zero_left]

theorem countPlus_apply (i : AllMode) (N : ℕ) (x : Space) (μ : AllOcc) :
    countPlus i N x μ = if μ.card ≤ N then ((μ.count i:ℂ)+1) * x μ else 0 := by
  rw [countPlus,ContinuousLinearMap.mul_apply,creation_adjoint,creation_cons,Nat.add_zero]
  split
  · simp only [raised,← mul_assoc,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ (μ.count i:ℝ)+1),Complex.ofReal_add,
      Complex.ofReal_natCast,Complex.ofReal_one]
  · rfl

def linkScale (i : Site) (μ : AllOcc) : ℝ :=
  Real.sqrt ((μ.count (Pair.left i):ℝ)+1) * Real.sqrt ((μ.count (Pair.right i):ℝ)+1)

theorem link_cons (i : Site) (N : ℕ) (x : Space) (μ : AllOcc) :
    link i N x (Pair.left i ::ₘ Pair.right i ::ₘ μ) =
      if μ.card + 2 ≤ N then (linkScale i μ:ℂ) * x μ else 0 := by
  rw [link,ContinuousLinearMap.mul_apply,creation_cons,Multiset.card_cons,Nat.add_zero]
  by_cases he : μ.card + 2 ≤ N
  · rw [if_pos (by omega),raised,creation_cons,if_pos he,if_pos he,raised,
      Multiset.count_cons_of_ne (Pair.distinct i),linkScale,Complex.ofReal_mul,mul_assoc]
  rw [if_neg he]
  split
  · rw [raised,creation_cons,if_neg he,mul_zero]
  · rfl

theorem link_adjoint (i : Site) (N : ℕ) (x : Space) (μ : AllOcc) :
    (link i N).adjoint x μ = if μ.card + 2 ≤ N then
      (linkScale i μ:ℂ) * x (Pair.left i ::ₘ Pair.right i ::ₘ μ) else 0 := by
  rw [link,show (creation (Pair.left i) N 0 * creation (Pair.right i) N 2).adjoint =
      (creation (Pair.right i) N 2).adjoint * (creation (Pair.left i) N 0).adjoint from
      ContinuousLinearMap.adjoint_comp _ _,ContinuousLinearMap.mul_apply,creation_adjoint]
  split
  next h =>
    rw [creation_adjoint,Multiset.card_cons,if_pos (by omega),
      Multiset.count_cons_of_ne (Pair.distinct i),linkScale,Complex.ofReal_mul]
    ring
  next => rfl

theorem creation_ae (i : AllMode) (hx : ParticleCap x n) (h : n+d ≤ N) :
    ∀ᵐ z ∂law AllMode, analyze AllMode (creation i N d x) z =
      conj (z i) * analyze AllMode x z := by
  letI := AntiWick.Infinite.allMode_countable
  apply raised_analyze_ae
  refine ((analyze AllMode).toContinuousLinearMap.hasSum (creation_sum i N d x)).congr_fun
    fun μ => ?_
  simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,AntiWick.Infinite.analyze_basis]
  by_cases hμ : x μ = 0
  · simp [raised,hμ]
  rw [if_pos (le_trans (Nat.add_le_add_right (hx μ hμ) d) h)]

#print axioms countPlus_apply
#print axioms link_cons
#print axioms link_adjoint
#print axioms creation_ae
end ADM.Quantum.Osgood.Quadratic
