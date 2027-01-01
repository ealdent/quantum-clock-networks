import GowdyChargeStrongSeries

/-! # Strong Jacobi derivatives in every fixed charge sector

On the span of the charged columns both evolutions have Hilbert
derivatives. Their coefficient expansions converge to these derivatives.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

private theorem coefficient_expansion {f : ℝ → Oscillator} {b : ℝ} {r : ℕ → ℂ}
    (hd : DifferentiableAt ℝ f b)
    (hc : ∀ j : ℕ, HasDerivAt (fun t => f t j) (r j) b) :
    HasSum (fun j : ℕ => r j • ket j) (deriv f b) := by
  have h (j : ℕ) : deriv f b j = r j := by
    have he := ((coordinate j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b hd.hasDerivAt
    rw [← coordinate_apply]
    exact he.unique ((hc j).congr_of_eventuallyEq
      (Eventually.of_forall fun t => coordinate_apply j (f t)))
  refine (lp.hasSum_single ENNReal.ofNat_ne_top (deriv f b)).congr_fun ?_
  intro j
  rw [h,ket,← lp.single_smul,smul_eq_mul,mul_one]

private theorem on_span (d : ℕ) (U : ℝ → Product.Op Oscillator) (b : ℝ)
    (hs : ∀ z, DifferentiableAt ℝ (fun t => U t (state d z)) b)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    DifferentiableAt ℝ (fun t => U t x) b := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨z,rfl⟩ := hx; exact hs z
  | zero => simp only [map_zero]; exact differentiableAt_const _
  | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
  | smul c u _ hu => simp only [map_smul]; exact hu.const_smul c

theorem evolve_differentiableAt (d : ℕ) (w a b : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    DifferentiableAt ℝ (fun t => evolve d w a t x) b := by
  refine on_span d (evolve d w a) b ?_ hx
  intro z
  simp only [evolve_state]
  have he := ((Real.hasDerivAt_exp b).const_sub (Real.exp a)).const_mul ((d:ℝ)/2*w)
  have hp : DifferentiableAt ℝ (fun t => Weyl.phase (offset d w a t)) b :=
    (VolumeSubtract.phase_deriv he).differentiableAt
  have ht := transport_evolves w a z.val
  exact hp.smul (state_differentiableAt d (Z := fun t => labelStep w a t z)
    (ht.du b).differentiableAt (ht.dv b).differentiableAt)

theorem shift_differentiableAt (d : ℕ) (g : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    DifferentiableAt ℝ (fun t => shift d t x) g := by
  refine on_span d (shift d) g ?_ hx
  intro z
  simp only [shift_state]
  have hd := (((hasDerivAt_id' g).ofReal_comp.const_mul Complex.I).div_const 2).mul_const
    (z.val.1 + z.val.2)
  exact state_differentiableAt d (Z := fun t => kickLabel t z)
    (hd.const_sub z.val.1).differentiableAt (hd.const_add z.val.2).differentiableAt

theorem evolve_hasSum (d : ℕ) (w a b : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    HasSum (fun j => row d w b (evolve d w a b x) j • ket j)
      (deriv (fun t => evolve d w a t x) b) :=
  coefficient_expansion (evolve_differentiableAt d w a b hx) (evolve_coeff_deriv d w a b x)

theorem shift_hasSum (d : ℕ) (g : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    HasSum (fun j => pushRow d (shift d g x) j • ket j) (deriv (fun t => shift d t x) g) :=
  coefficient_expansion (shift_differentiableAt d g hx) (shift_coeff_deriv d g x)

theorem evolve_deriv (d : ℕ) (w a b : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    HasDerivAt (fun t => evolve d w a t x)
      (∑' j, row d w b (evolve d w a b x) j • ket j) b :=
  (evolve_differentiableAt d w a b hx).hasDerivAt.congr_deriv
    (evolve_hasSum d w a b hx).tsum_eq.symm

theorem shift_deriv (d : ℕ) (g : ℝ)
    {x : Oscillator} (hx : x ∈ Submodule.span ℂ (Set.range (state d))) :
    HasDerivAt (fun t => shift d t x) (∑' j, pushRow d (shift d g x) j • ket j) g :=
  (shift_differentiableAt d g hx).hasDerivAt.congr_deriv (shift_hasSum d g hx).tsum_eq.symm

theorem evolve_state_deriv (d : ℕ) (w a b : ℝ) (z : Labels) :
    HasDerivAt (fun t => evolve d w a t (state d z))
      (∑' j, row d w b (evolve d w a b (state d z)) j • ket j) b :=
  evolve_deriv d w a b (Submodule.subset_span (Set.mem_range_self z))

theorem shift_state_deriv (d : ℕ) (g : ℝ) (z : Labels) :
    HasDerivAt (fun t => shift d t (state d z))
      (∑' j, pushRow d (shift d g (state d z)) j • ket j) g :=
  shift_deriv d g (Submodule.subset_span (Set.mem_range_self z))

#print axioms evolve_differentiableAt
#print axioms shift_differentiableAt
#print axioms evolve_hasSum
#print axioms shift_hasSum
#print axioms evolve_deriv
#print axioms shift_deriv
#print axioms evolve_state_deriv
#print axioms shift_state_deriv

end ADM.Gowdy.VolumeUV.Charged
