import LatticeTTRotation
import LatticeTTNorm

/-! # Normalized polarizations exist on every nonzero lattice ray

Project the square of a transverse vector, then apply the wavevector
cross product to obtain its orthogonal partner. This construction does
not require a globally chosen continuous frame on the sphere. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private theorem transverse_vector (p : Lattice) :
    ∃ u : Vec ℝ, moment p u = 0 ∧ 0 < diag (outer u u) := by
  by_cases h : p 0 = 0
  · refine ⟨![1,0,0],?_⟩
    simp [moment,h,diag,outer,Fin.sum_univ_three]
  · refine ⟨![-(p 1:ℝ),(p 0:ℝ),0],?_⟩
    have e : (p 0:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    simp [moment,diag,outer,Fin.sum_univ_three]
    constructor
    · ring
    · nlinarith [sq_pos_of_ne_zero e,sq_nonneg (p 1:ℝ)]

private theorem norm_outer (u : Vec ℝ) :
    pair (outer u u) (outer u u) = diag (outer u u)^2 := by
  simp only [pair,outer,diag,Fin.sum_univ_three]
  ring

private theorem longitudinal_outer (p : Lattice) (u v : Vec ℝ) :
    pair (outer u u) (longitudinal p v) = 2 * moment p u * dot u v := by
  simp only [pair,outer,longitudinal,moment,dot,Fin.sum_univ_three]
  ring

private theorem projected_norm {p : Lattice} (hp : p ≠ 0) {u : Vec ℝ} (h : moment p u = 0) :
    pair (projectTT p (outer u u)) (projectTT p (outer u u)) = diag (outer u u)^2 / 2 := by
  have hs : Sym (outer u u) := fun i j => mul_comm (u i) (u j)
  have hr : radial p (outer u u) = 0 := by
    funext j
    have e : radial p (outer u u) j = moment p u * u j := by
      simp only [radial,outer,moment,Finset.sum_mul,mul_assoc]
    rw [e,h,zero_mul,Pi.zero_apply]
  have ha : axial p (outer u u) = 0 := by simp [axial,hr,moment]
  rw [test_project (projected hp hs),pair_comm,projectTT,pair_sub,norm_outer,removed,pair_add,
    longitudinal_outer,h,pair_mul,pair_comm (outer u u) delta,pair_delta,tracePart,ha]
  ring

theorem exists_normalized {p : Lattice} (hp : p ≠ 0) :
    ∃ A : Tensor ℝ, TT p A ∧ pair A A = 2 := by
  obtain ⟨u,hu,hd⟩ := transverse_vector p
  have hs : Sym (outer u u) := fun i j => mul_comm (u i) (u j)
  refine ⟨(2 / diag (outer u u)) • projectTT p (outer u u),(projected hp hs).scale _,?_⟩
  rw [pair_mul,pair_comm,pair_mul,projected_norm hp hu]
  field_simp [hd.ne']

theorem exists_pair {p : Lattice} (hp : p ≠ 0) :
    ∃ A B : Tensor ℝ, TT p A ∧ TT p B ∧ pair A A = 2 ∧ pair B B = 2 ∧ pair A B = 0 := by
  obtain ⟨A,h,ha⟩ := exists_normalized hp
  obtain ⟨ht,ho,hn⟩ := partner_normalized hp h
  exact ⟨A,orthogonalPartner p A,h,ht,ha,hn.trans ha,ho⟩

theorem four_tests {p : Lattice} (hp : p ≠ 0) (r : ℝ) :
    ∃ A B : Tensor ℝ, TT p A ∧ TT p B ∧
      pairing (mode p A r) (mode p A r) = 1 ∧
      pairing (mode p B r) (mode p B r) = 1 ∧
      (∀ s t, pairing (mode p A s) (mode p B t) = 0) ∧
      (∀ D E, pairing (mode p D (r+Real.pi/2)) (mode p E r) = 0) := by
  obtain ⟨A,B,h,g,a,b,h₀⟩ := exists_pair hp
  refine ⟨A,B,h,g,normalized hp a r,normalized hp b r,?_,fun _ _ => quadratures hp _ _ r⟩
  intro s t
  rw [pairing_mode hp,h₀,zero_mul,zero_div]

#print axioms exists_normalized
#print axioms exists_pair
#print axioms four_tests
end ADM.Quantum.LatticeTT
