import TorusStaticCurvFlat
import TorusStaticCurvPoint

/-! # Uniform comparison of the curvature coefficients

Separate the change in the densitized inverse and the two changes
in the raised connection. No derivatives of the coefficients enter. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

open EinsteinVertex (contract_add₁ contract_add₂ contract_add₃)

def integrand (B D : Tensor R) (C : Connection R) : R :=
  EinsteinVertex.contract D (raised B C) (raised B C)

theorem split (B D : Tensor R) (C : Connection R) :
    integrand B D C - EinsteinVertex.contract delta C C =
      EinsteinVertex.contract (D-delta) (raised B C) (raised B C) +
      EinsteinVertex.contract delta (raised (B-delta) C) (raised B C) +
      EinsteinVertex.contract delta C (raised (B-delta) C) := by
  have a := contract_add₁ (D-delta) delta (raised B C) (raised B C)
  have b := contract_add₂ delta (raised (B-delta) C) (raised B C) C
  have c := contract_add₃ delta C (raised (B-delta) C) C
  rw [sub_add_cancel] at a
  rw [← raised_split] at b c
  rw [integrand,a,b,c]
  abel

variable {B D X : Tensor R} {x : Point} {n : ℝ} {z : Q}

/-- An absolute pointwise error bound, with no condition on X. -/
theorem pointwise (hb : Cap x (B-delta) n) (hd : Cap x (D-delta) n) (hs : n ≤ 1/9)
    (X : Tensor R) :
    |eval x (integrand B D (connectionLinear X) -
      EinsteinVertex.contract delta (connectionLinear X) (connectionLinear X))| ≤
      3200*n * eval x (gradSq X) := by
  obtain ⟨m,hm,he,hg⟩ := grad_bound x X
  have h₀ := linear_cap hg
  have h₁ := raised_near hb h₀ hm hs
  have h₂ := raised_cap hb h₀
  have hn : 0 ≤ n := (abs_nonneg _).trans (hb 0 0)
  rw [split,map_add,map_add,← he]
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (contract_cap hd h₁ h₁) (contract_cap (Cap.delta x) h₂ h₁)))
    (contract_cap (Cap.delta x) h₀ h₂)).trans ?_
  linarith only [mul_nonneg hn (sq_nonneg m)]

/-- Uniform relative estimate before imposing transversality. -/
theorem error_bound (hb : ∀ x, Cap x ((g z).b-delta) n)
    (hd : ∀ x, Cap x ((g z).dens-delta) n) (hs : n ≤ 1/9) (X : Tensor R) :
    |coeff z X - EinsteinVertex.quadratic X| ≤ 3200*n * energy X := by
  let F := integrand (g z).b (g z).dens (connectionLinear X) -
    EinsteinVertex.contract delta (connectionLinear X) (connectionLinear X)
  have h (x : Point) : |eval x F| ≤ eval x ((3200*n:ℝ) • gradSq X) := by
    rw [map_smul,smul_eq_mul]
    exact pointwise (hb x) (hd x) hs X
  have e : coeff z X - EinsteinVertex.quadratic X = avg F := by
    rw [show F = _ from rfl,map_sub]
    rfl
  rw [e,energy,← smul_eq_mul,← map_smul]
  refine abs_le.mpr ⟨?_,LatticeGauge.compare fun x => (abs_le.mp (h x)).2⟩
  rw [← map_neg]
  exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (h x)).1

theorem sharp_bounds (hx : Free X)
    (hb : ∀ x, Cap x ((g z).b-delta) n)
    (hd : ∀ x, Cap x ((g z).dens-delta) n) (hs : n ≤ 1/25600) :
    1/8 * energy X ≤ -coeff z X ∧ -coeff z X ≤ 3/8 * energy X := by
  have h := error_bound hb hd (by linarith) X
  rw [quadratic_eq hx] at h
  have e := mul_le_mul_of_nonneg_right hs (energy_nonneg X)
  constructor <;> linarith only [e,(abs_le.mp h).1,(abs_le.mp h).2]

theorem bounds (hx : Free X) (hz : Near z) :
    1/8 * energy X ≤ -coeff z X ∧ -coeff z X ≤ 1/2 * energy X := by
  obtain ⟨lo,hi⟩ := sharp_bounds hx hz.1 hz.2 (by norm_num [radius])
  exact ⟨lo,by linarith [energy_nonneg X]⟩

#print axioms split
#print axioms pointwise
#print axioms error_bound
#print axioms sharp_bounds
#print axioms bounds
end ADM.Quantum.TorusStaticCurv
