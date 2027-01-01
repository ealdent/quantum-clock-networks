import TorusCanonicalRadiationRead

/-! # Ordered products and unequal-time commutators on the neutral carrier -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve dynamics_law)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

/-- An actual physical observation, in the initial physical frame. -/
abbrev carrierReading (s c : ℝ) (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    (t : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) : End :=
  observe (light s c t) (carrierOp J R L B).val

theorem carrierReading_norm (s c : ℝ) (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    (t : ℝ) (B : Fock.Space →L[ℂ] Fock.Space) :
    ‖carrierReading s c J R L t B‖ ≤ ‖B‖ := by
  rw [carrierReading,observe_norm]
  exact carrierOp_norm J R L B

variable {T V : Type*} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace V] [CompactSpace V] {D : ℝ}
  {B : T → Fock.Space →L[ℂ] Fock.Space} {G : V → Fock.Space →L[ℂ] Fock.Space}

theorem radiation_image_compact (s c a : ℝ) (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) :
    ∃ K' : Set Fock.Space, IsCompact K' ∧ ∀ x ∈ K, ∀ t, |t| ≤ a → ∀ i,
      radiation s c t (B i) x ∈ K' := by
  let M := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  have hK' := radiation_family_image hb hc (radiationTube_compact M hK)
  refine ⟨_,radiationTube_compact M hK',fun x hx t ht i =>
    radiate_mem (elapsed_bound s c ht) ?_⟩
  exact ⟨(i,Fock.flow (elapsed s c t) x),
    ⟨mem_univ _,radiationTube_mem (elapsed_bound s c ht) hx⟩,rfl⟩

/-- Both operations and both times may be chosen independently after
the two cutoffs. The middle state need not belong to the original compact. -/
theorem radiation_product_family (s c a : ℝ) (J : Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hg : ∀ j, ‖G j‖ ≤ D) (hd : ∀ x, Continuous (fun j => G j x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ t u, |t| ≤ a → |u| ≤ a → ∀ i j,
        ‖(carrierReading s c J rl.1 rl.2 t (B i) * carrierReading s c J rl.1 rl.2 u (G j))
            (J.physical rl.1 x) -
          J.physical rl.1 ((radiation s c t (B i) * radiation s c u (G j)) x)‖ < ε := by
  let η := ε / (|C| + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K',hK',himage⟩ := radiation_image_compact s c a hg hd hK
  filter_upwards [radiation_family s c a J hg hd hK hη,
    radiation_family s c a J hb hc hK' hη] with rl hG hB x hx t u ht hu i j
  let P := carrierReading s c J rl.1 rl.2 t (B i)
  let y := radiation s c u (G j) x
  have hp : ‖P‖ ≤ |C| := (carrierReading_norm _ _ _ _ _ _ _).trans
    ((hb i).trans (le_abs_self C))
  have hy := hB y (himage x hx u hu j) t ht i
  simp only [ContinuousLinearMap.mul_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P (J.physical rl.1 y)) _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ hy).trans_eq (show |C| * η + η = ε from ?_))
  · rw [← map_sub]
    exact (P.le_opNorm _).trans (mul_le_mul hp (hG x hx u hu j).le
      (norm_nonneg _) (abs_nonneg _))
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : |C| + 1 ≠ 0)

theorem radiation_commutator_family (s c a : ℝ) (J : Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hg : ∀ j, ‖G j‖ ≤ D) (hd : ∀ x, Continuous (fun j => G j x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ t u, |t| ≤ a → |u| ≤ a → ∀ i j,
        ‖(carrierReading s c J rl.1 rl.2 t (B i) * carrierReading s c J rl.1 rl.2 u (G j) -
            carrierReading s c J rl.1 rl.2 u (G j) * carrierReading s c J rl.1 rl.2 t (B i))
            (J.physical rl.1 x) -
          J.physical rl.1 ((radiation s c t (B i) * radiation s c u (G j) -
            radiation s c u (G j) * radiation s c t (B i)) x)‖ < ε := by
  filter_upwards [radiation_product_family s c a J hb hc hg hd hK (half_pos he),
    radiation_product_family s c a J hg hd hb hc hK (half_pos he)]
      with rl hBG hGB x hx t u ht hu i j
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hBG x hx t u ht hu i j)
    (hGB x hx u t hu ht j i)).trans_eq (add_halves _))

theorem radiation_commutator (s c a : ℝ) (J : Reserve E)
    (B G : Fock.Space →L[ℂ] Fock.Space) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ t u, |t| ≤ a → |u| ≤ a →
        ‖(carrierReading s c J rl.1 rl.2 t B * carrierReading s c J rl.1 rl.2 u G -
            carrierReading s c J rl.1 rl.2 u G * carrierReading s c J rl.1 rl.2 t B)
            (J.physical rl.1 x) -
          J.physical rl.1 ((radiation s c t B * radiation s c u G -
            radiation s c u G * radiation s c t B) x)‖ < ε := by
  filter_upwards [radiation_commutator_family s c a J
    (B := fun _ : Unit => B) (C := ‖B‖) (fun _ => le_rfl) (fun _ => continuous_const)
    (G := fun _ : Unit => G) (D := ‖G‖) (fun _ => le_rfl) (fun _ => continuous_const) hK he]
    with rl h x hx t u ht hu
  exact h x hx t u ht hu () ()

#print axioms radiation_product_family
#print axioms radiation_commutator_family
#print axioms radiation_commutator

end ADM.Quantum.Osgood.Quadratic.Canonical
