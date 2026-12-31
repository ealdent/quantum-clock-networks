import TorusCanonicalEndpointBand

/-! Exact joint vacancy on every finite active set between arbitrary
endpoints, and a uniform decay estimate away from the time diagonal. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

open Real (sinh cos sin exp)
open Pair.Escape (high high_injective)
open Action (transferA transferB alpha beta)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {r k a δ : ℝ} {u : Atlas s c}

theorem transfer_norm (k r t : ℝ) :
    ‖transferA k t r‖^2 = 1 + ‖transferB k t r‖^2 := by
  have h := Action.preserves k t r
  rw [Complex.mul_conj',Complex.mul_conj'] at h
  apply sub_eq_iff_eq_add.mp
  exact_mod_cast h

theorem transfer_rev (k r t : ℝ) : transferB k t r = -transferB k r t := by
  unfold transferB
  ring

theorem vacuum_equations (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A) (r t : ℝ) :
    Escape.Equations i (transferA (gain s c i) t r) (transferB (gain s c i) t r)
      (physicalU s c A r t vacuum).val := by
  intro d
  have hv : regular vacuum.val := regular_basis _
  rw [physicalU_apply]
  apply (propagate s c A t r).injective
  rw [←propagate_annihilate_between s hc hi d t r (propagate_preserves_regular _ _ _ _ _ hv),
    propagate_comp,propagate_self,map_zero]
  exact Implement.lower_zero (Multiset.notMem_zero _)

theorem exact_product (s : ℝ) (hc : c ≠ 0) (r t : ℝ) (hs : S ⊆ A) :
    (∏ i ∈ S, charge s c r t i) * ‖transport s c A r t (clear S) vacuum‖^2 = 1 := by
  rw [transport_apply,LinearIsometryEquiv.norm_map]
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,one_mul,←Singular.vector_vacancy]
    simp [vacancy,quiet,Pair.Escape.mass_sum (physicalU s c A r t vacuum) |>.tsum_eq,show ‖vacuum.val‖ = 1 from vacuum_unit]
  | @insert i S hi ih =>
    have he := vacuum_equations s hc (hs (Finset.mem_insert_self _ _)) r t
    have hv : regular (physicalU s c A r t vacuum).val :=
      propagate_preserves_regular _ _ _ _ _ (regular_basis _)
    have hd := he.vacancy (v:=physicalU s c A r t vacuum) hv (transfer_norm _ _ _) hi
    rw [transfer_norm (gain s c i) r t,transfer_rev (gain s c i) r t,norm_neg] at hd
    rw [Finset.prod_insert hi,mul_comm (charge _ _ _ _ _),mul_assoc]
    exact (congrArg ((∏ j ∈ S, charge s c r t j) * ·) hd).trans
      (ih ((Finset.subset_insert _ _).trans hs))

def decay (δ : ℝ) (n : ℕ) := ((1 + margin δ ^ 2)⁻¹)^n

theorem decay_zero (hd : 0 < δ) : Tendsto (decay δ) atTop (𝓝 0) := by
  have h : 1 < 1 + margin δ ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos (margin_pos hd))
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)

theorem vacuum_price (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
      ∀ A : Finset Site, band n ⊆ A →
        ‖transport s c A r t (clear (band n)) vacuum‖^2 ≤ decay δ n := by
  filter_upwards [band_charge s hc a hd] with n hn r t hr ht hgap A hA
  rw [decay,inv_pow,←one_div,le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hn r t hr ht hgap) (sq_nonneg _)).trans_eq
    (exact_product s hc r t hA)

#print axioms transfer_norm
#print axioms vacuum_equations
#print axioms exact_product
#print axioms vacuum_price
#print axioms decay_zero

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
