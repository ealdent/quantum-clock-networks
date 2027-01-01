import TorusQuadraticCoreOps

/-! Exact matrix diagonal, including the scalar anti-Wick contribution. -/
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

def offset (s c : ℝ) (A : Finset Site) (t : ℝ) (μ : AllOcc) : ℝ :=
  ∑ i ∈ A, Pair.A (Pair.gain s c i) t *
    ((μ.count (Pair.left i):ℝ) + (μ.count (Pair.right i):ℝ) + 2)

theorem cap_basis (μ : AllOcc) : ParticleCap (basis AllMode μ) μ.card := by
  intro ν h
  by_contra! hu
  apply h
  have hv : ν ≠ μ := fun e => by rw [e] at hu; omega
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hv]

private theorem offdiag {μ ν : AllOcc} (h : ν.card ≠ μ.card) :
    basis AllMode μ ν = 0 := by
  have hv : ν ≠ μ := fun e => h (congrArg Multiset.card e)
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hv]

theorem core_diagonal (s c : ℝ) (A : Finset Site) (t : ℝ) (μ : AllOcc)
    (hn : μ.card ≤ N) :
    ⟪basis AllMode μ,core s c A N t (basis AllMode μ)⟫_ℂ = (offset s c A t μ:ℂ) := by
  rw [basis_left,core_coeff,offset,Complex.ofReal_sum]
  have hb : basis AllMode μ μ = 1 := by
    rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_pos rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : link i N (basis AllMode μ) μ = 0 := by
    rcases link_cases i μ with hh | ⟨ν,rfl⟩
    · exact hh N _
    have hz := offdiag (μ:=Pair.left i ::ₘ Pair.right i ::ₘ ν) (ν:=ν)
      (by simp only [Multiset.card_cons]; omega)
    simp [link_cons,hz]
  have h1 := offdiag (ν:=Pair.left i ::ₘ Pair.right i ::ₘ μ) (μ:=μ) (by simp only [Multiset.card_cons]; omega)
  simp only [block_coeff,countPlus_apply,link_adjoint,h0,h1,if_pos hn,ite_self,mul_zero,
    add_zero,hb,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  ring

theorem core_vacuum (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) :
    ⟪AntiWick.Infinite.vacuum.val,core s c A N t AntiWick.Infinite.vacuum.val⟫_ℂ =
      ((∑ i ∈ A, 2 * Pair.A (Pair.gain s c i) t : ℝ):ℂ) := by
  refine (core_diagonal s c A t 0 (N:=N) (Nat.zero_le _)).trans ?_
  simp [offset,mul_comm]

theorem offset_step (s c : ℝ) (t : ℝ) {A : Finset Site} {i : Site} (hi : i ∈ A)
    (μ : AllOcc) :
    offset s c A t (Pair.left i ::ₘ Pair.right i ::ₘ μ) =
      offset s c A t μ + 2 * Pair.A (Pair.gain s c i) t := by
  rw [← sub_eq_iff_eq_add',offset,offset,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [Pair.left,Pair.right]
    ring
  intro j _ h
  simp [Pair.left,Pair.right,h]

#print axioms core_diagonal
#print axioms core_vacuum
#print axioms offset_step
end ADM.Quantum.Osgood.Quadratic
