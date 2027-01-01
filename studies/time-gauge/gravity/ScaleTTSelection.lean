import ScaleTTRotation

/-! # The chart Hamiltonian obeys the exact three momentum selection rules -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}

theorem radial_twist (a : Mode S → ℂ) (ha : ∀ i, ‖a i‖ = 1) (z : Phase (Mode S)) :
    radial (twist a z) = radial z := by
  simp only [radial,twist,Complex.normSq_eq_norm_sq,norm_mul,ha,one_mul]

variable (b : Frame) (u : LatticeChart.Chart S s c)

theorem kernel_twist (h : Inside s u.t ((r,0,0) : Input S)) (j : I) (t : ℝ) :
    kernel b u ∘ twist (phase (component j) t) =ᶠ[𝓝 (origin r)] kernel b u := by
  let a := phase (component (S := S) j) t
  have he : ∀ᶠ z in 𝓝 (origin r), Inside s u.t (b.decode S z) :=
    (b.decode S).continuous.continuousAt.eventually (by rw [b.decode_origin]; exact h.nhds)
  have ht : Tendsto (twist a) (𝓝 (origin r)) (𝓝 (origin r)) := by
    simpa using (twist_cont a).tendsto (origin r)
  filter_upwards [he,ht.eventually he] with z hz hw
  unfold a at hw
  rw [b.decode_twist] at hw
  rw [Function.comp_apply,kernel,kernel,radial_twist _ (phase_norm _ _),
    b.decode_twist,u.invariant_on _ hz hw]

theorem matrix_sector (h : Inside s u.t ((r,0,0) : Input S))
    {μ ν : Occ S} (hn : matrix b u r μ ν ≠ 0) : momentum μ = momentum ν := by
  funext j
  by_contra he
  have hq : charge (component j) (labels μ ν) ≠ 0 := by
    rw [labels_charge]
    exact sub_ne_zero.mpr (Ne.symm he)
  apply hn
  rw [matrix,Bargmann.entry,charge_selection (kernel_origin_smooth b u h) (kernel_twist b u h j) hq,zero_div]

theorem matrix_hermitian (h : Inside s u.t ((r,0,0) : Input S)) (μ ν : Occ S) :
    matrix b u r μ ν = conj (matrix b u r ν μ) :=
  hermitian (kernel_origin_smooth b u h) (Eventually.of_forall (kernel_real b u)) μ ν

theorem matrix_smooth (h : Inside s u.t ((r,0,0) : Input S)) (μ ν : Occ S) :
    ContDiffAt ℝ ∞ (fun y => matrix b u y μ ν) r :=
  entry_smooth (kernel_origin_smooth b u h) μ ν

#print axioms kernel_twist
#print axioms matrix_sector
#print axioms matrix_hermitian
#print axioms matrix_smooth

end ADM.Quantum.ScaleTT
