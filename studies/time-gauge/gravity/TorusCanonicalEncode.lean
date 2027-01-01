import TorusCanonicalEncodeBase

/-! # Common finite-label thresholds for strongly continuous radiative operations -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllOcc momentum ket)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode slots allSlots)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

/-- The two tails are taken solely in the source tower. In particular the
estimate contains neither a reserve size nor the occupation cost. -/
theorem carrierOp_error (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    (B : Fock.Space →L[ℂ] Fock.Space) (x : Fock.Space) :
    ‖(carrierOp J R L B).val (J.physical R x) - J.physical R (B x)‖ ≤
      2*‖B‖*‖carrierCut L x - x‖ + ‖carrierCut L (B x) - B x‖ := by
  let P := (carrierOp J R L B).val
  let j := J.physical R
  let y := carrierCut L x
  have h1 : ‖P (j x) - P (j y)‖ ≤ ‖B‖ * ‖y-x‖ := by
    rw [← map_sub,← map_sub,norm_sub_rev y x]
    exact (P.le_of_opNorm_le (carrierOp_norm J R L B) _).trans_eq (by
      rw [LinearIsometry.norm_map])
  have h2 : ‖P (j y) - j (carrierCut L (B x))‖ ≤ ‖B‖ * ‖y-x‖ := by
    rw [show P (j y) = j (carrierCut L (B y)) from carrierOp_cut J R L B x,
      ← map_sub,LinearIsometry.norm_map,← map_sub,← map_sub]
    exact (carrierCut_norm L _).trans (B.le_opNorm _)
  have h3 : ‖j (carrierCut L (B x)) - j (B x)‖ = ‖carrierCut L (B x) - B x‖ := by
    rw [← map_sub,LinearIsometry.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub (P (j x)) (P (j y)) (j (B x))).trans ?_
  refine (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
    (j (carrierCut L (B x))) _).trans (add_le_add h2 h3.le))).trans_eq ?_
  dsimp only [y]
  ring

/-- One finite list threshold works for all reserve laws, scales and
operators with a common bound, provided the inputs and outputs stay in the
indicated compact sets. The support sites themselves do depend on the reserve. -/
theorem carrierOp_compact (C : ℝ) (hK : IsCompact K) (hK' : IsCompact K') (he : 0 < ε) :
    ∀ᶠ L : Finset (Multiset WaveMode) in atTop, ∀ {E : Fock.Lift.Scheme}
      (J : Reserve E) (R : ℕ) (B : Fock.Space →L[ℂ] Fock.Space),
      ‖B‖ ≤ C → ∀ x ∈ K, B x ∈ K' →
        ‖(carrierOp J R L B).val (J.physical R x) - J.physical R (B x)‖ < ε := by
  let η := ε / (2*|C|+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [carrierCut_compact hK hη,carrierCut_compact hK' hη]
    with L hL hL' E J R B hb x hx hx'
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C))
    (by norm_num : (0:ℝ) ≤ 2)) (hL x hx).le (norm_nonneg _) (by positivity)
  refine (carrierOp_error J R L B x).trans_lt
    ((add_lt_add_of_le_of_lt ht (hL' _ hx')).trans_eq ?_)
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : 2*|C|+1 ≠ 0)

theorem carrierOp_limit (B : Fock.Space →L[ℂ] Fock.Space) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ L : Finset (Multiset WaveMode) in atTop, ∀ {E : Fock.Lift.Scheme}
      (J : Reserve E) (R : ℕ), ∀ x ∈ K,
      ‖(carrierOp J R L B).val (J.physical R x) - J.physical R (B x)‖ < ε := by
  filter_upwards [carrierOp_compact ‖B‖ hK (hK.image B.continuous) he] with L hL E J R x hx
  exact hL J R B le_rfl x hx (mem_image_of_mem _ hx)

variable {T : Type*} [TopologicalSpace T] {B : T → Fock.Space →L[ℂ] Fock.Space}

/-- Uniformity also holds in a compact calibration parameter. Strong
continuity of the operations suffices. -/
theorem carrierOp_family [CompactSpace T] (hb : ∀ t, ‖B t‖ ≤ C)
    (hc : ∀ x, Continuous (fun t => B t x)) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ L : Finset (Multiset WaveMode) in atTop, ∀ {E : Fock.Lift.Scheme}
      (J : Reserve E) (R : ℕ), ∀ x ∈ K, ∀ t : T,
      ‖(carrierOp J R L (B t)).val (J.physical R x) - J.physical R (B t x)‖ < ε := by
  have hg : Continuous (fun z : T × Fock.Space => B z.1 z.2) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine (((hc x.2).comp continuous_fst).tendsto x).congr_dist ?_
    have ht : Tendsto (fun z : T × Fock.Space => C * dist x.2 z.2) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self,mul_zero] using
        ((tendsto_const_nhds (x:=x.2)).dist (continuous_snd.tendsto x)).const_mul C
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) ht
    simp only [Function.comp_apply,dist_eq_norm,← map_sub]
    exact (B z.1).le_of_opNorm_le (hb _) _
  have hK' := (isCompact_univ.prod hK).image hg
  filter_upwards [carrierOp_compact C hK hK' he] with L hL E J R x hx t
  exact hL J R (B t) (hb t) x hx ⟨(t,x),⟨mem_univ _,hx⟩,rfl⟩

/-- At fixed finite compression a strongly continuous family becomes
operator-norm continuous. -/
theorem carrierOp_continuous (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    (hc : ∀ x, Continuous (fun t => B t x)) :
    Continuous (fun t => (carrierOp J R L (B t)).val) := by
  simp only [carrierOp,Encoding.encode_val]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact (continuous_const.inner (𝕜:=ℂ) (hc _)).smul continuous_const

#print axioms carrierOp_error
#print axioms carrierOp_compact
#print axioms carrierOp_limit
#print axioms carrierOp_family
#print axioms carrierOp_continuous

end ADM.Quantum.Osgood.Quadratic.Canonical
