import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # The finite, time-dependent Schrödinger constraint

All assumptions are on the entries. The evolution variable is real, the
state and its inner product are complex. No spectral gaps are required.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

/-- The Hilbert space on a time slice, with the counting inner product. -/
abbrev State (ι : Type) := EuclideanSpace ℂ ι

/-- Entrywise data on any open interval, possibly unbounded. -/
structure Window {ι : Type} (H : ℝ → ι → ι → ℂ) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  convex : Convex ℝ J
  continuous : ∀ i j, ContinuousOn (fun t => H t i j) J
  hermitian : ∀ t ∈ J, ∀ i j, H t i j = conj (H t j i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

omit [DecidableEq ι] in
/-- One interval for the whole matrix, independent of coupling and state. -/
theorem window_of_smooth
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun t => H t i j) s)
    (hH : ∀ᶠ t in 𝓝 s, ∀ i j, H t i j = conj (H t j i)) :
    ∃ ε > 0, Window H (Ioo (s - ε) (s + ε)) := by
  have h : ∀ᶠ t in 𝓝 s, ∀ i j, ContinuousAt (fun u => H u i j) t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hj : ContDiffAt ℝ 1 (fun u => H u i j) s := (hC i j).of_le (by simp)
    exact (hj.eventually (by simp)).mono fun _ ht => ht.continuousAt
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (h.and hH)
  rw [Real.ball_eq_Ioo] at hsub
  exact ⟨ε, hε, isOpen_Ioo, convex_Ioo _ _,
    fun i j _ ht => ((hsub ht).1 i j).continuousWithinAt, fun _ ht => (hsub ht).2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Window.restrict (W : Window H J) (ho : IsOpen K) (hc : Convex ℝ K) (h : K ⊆ J) :
    Window H K :=
  ⟨ho, hc, fun i j => (W.continuous i j).mono h, fun t ht => W.hermitian t (h ht)⟩

/-- Converting the entry table to its action is itself a complex linear map. -/
def hamiltonian : (ι → ι → ℂ) ≃ₗ[ℂ] (State ι →L[ℂ] State ι) :=
  (Matrix.ofLinearEquiv ℂ).trans (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)

theorem hamiltonian_apply (A : ι → ι → ℂ) (x : State ι) (i : ι) :
    hamiltonian A x i = ∑ j, A i j * x j := rfl

/-- The real-time vector field, in units where the equation is i ψ' = κ H ψ. -/
def generator (κ : ℝ) (A : ι → ι → ℂ) : State ι →L[ℂ] State ι :=
  (-Complex.I * (κ : ℂ)) • hamiltonian A

theorem generator_apply (κ : ℝ) (A : ι → ι → ℂ) (x : State ι) (i : ι) :
    generator κ A x i = -Complex.I * (κ : ℂ) * ∑ j, A i j * x j := rfl

theorem generator_equation (κ : ℝ) (A : ι → ι → ℂ) (x : State ι) :
    Complex.I • generator κ A x = (κ : ℂ) • hamiltonian A x := by
  change Complex.I • ((-Complex.I * (κ : ℂ)) • hamiltonian A x) = _
  rw [smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem Window.continuous_generator (W : Window H J) (κ : ℝ) :
    ContinuousOn (fun t => generator κ (H t)) J := by
  have h : ContinuousOn H J := continuousOn_pi.mpr fun i => continuousOn_pi.mpr (W.continuous i)
  have hc : Continuous (fun A : ι → ι → ℂ => hamiltonian A) :=
    (hamiltonian (ι := ι)).toLinearMap.continuous_of_finiteDimensional
  exact (hc.comp_continuousOn h).const_smul (-Complex.I * (κ : ℂ))

theorem hamiltonian_symmetric {A : ι → ι → ℂ}
    (hA : ∀ i j, A i j = conj (A j i)) (x y : State ι) :
    ⟪x, hamiltonian A y⟫_ℂ = ⟪hamiltonian A x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, hamiltonian_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i]
  ring

theorem generator_skew {A : ι → ι → ℂ} (κ : ℝ)
    (hA : ∀ i j, A i j = conj (A j i)) (x y : State ι) :
    ⟪x, generator κ A y⟫_ℂ + ⟪generator κ A x, y⟫_ℂ = 0 := by
  simp only [generator, ContinuousLinearMap.smul_apply, inner_smul_right, inner_smul_left,
    hamiltonian_symmetric hA, map_mul, Complex.conj_neg_I, Complex.conj_ofReal]
  ring

/-- A solution on the interval. Values away from the interval are unrestricted. -/
def Solves (κ : ℝ) (H : ℝ → ι → ι → ℂ) (J : Set ℝ) (ψ : ℝ → State ι) : Prop :=
  ∀ t ∈ J, HasDerivAt ψ (generator κ (H t) (ψ t)) t

omit [DecidableEq ι] in
theorem hasDerivAt_coordinates {x : State ι} :
    HasDerivAt ψ x t ↔ ∀ i, HasDerivAt (fun u => ψ u i) (x i) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)
  constructor
  · intro h
    exact hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)
  · intro h
    have h' : HasDerivAt (fun u i => ψ u i) (fun i => x i) t := hasDerivAt_pi.mpr h
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h'

theorem solves_iff_coordinates :
    Solves κ H J ψ ↔ ∀ t ∈ J, ∀ i, HasDerivAt (fun u => ψ u i)
      (-Complex.I * (κ : ℂ) * ∑ j, H t i j * ψ t j) t := by
  simp only [Solves, hasDerivAt_coordinates, generator_apply]

theorem Solves.equation (h : Solves κ H J ψ) (ht : t ∈ J) :
    Complex.I • deriv ψ t = (κ : ℂ) • hamiltonian (H t) (ψ t) := by
  rw [(h t ht).deriv, generator_equation]

theorem Solves.mono (h : Solves κ H J ψ) (hK : K ⊆ J) : Solves κ H K ψ :=
  fun t ht => h t (hK ht)

theorem Solves.add (h : Solves κ H J ψ) (g : Solves κ H J φ) : Solves κ H J (ψ + φ) := by
  intro t ht
  rw [Pi.add_apply, map_add]
  exact (h t ht).add (g t ht)

theorem Solves.sub (h : Solves κ H J ψ) (g : Solves κ H J φ) : Solves κ H J (ψ - φ) := by
  intro t ht
  rw [Pi.sub_apply, map_sub]
  exact (h t ht).sub (g t ht)

theorem Solves.smul (h : Solves κ H J ψ) (c : ℂ) : Solves κ H J (c • ψ) := by
  intro t ht
  rw [Pi.smul_apply, map_smul]
  exact (h t ht).const_smul c

/-- The full complex pairing is conserved, including its phase. -/
theorem Window.inner_eq (W : Window H J) (h : Solves κ H J ψ) (g : Solves κ H J φ)
    (hs : s ∈ J) (ht : t ∈ J) : ⟪ψ t, φ t⟫_ℂ = ⟪ψ s, φ s⟫_ℂ := by
  have hd (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun v => ⟪ψ v, φ v⟫_ℂ) 0 u := by
    have e := (h u hu).inner ℂ (g u hu)
    rwa [generator_skew κ (W.hermitian u hu)] at e
  exact W.isOpen.is_const_of_deriv_eq_zero W.convex.isPreconnected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

theorem Window.norm_eq (W : Window H J) (h : Solves κ H J ψ)
    (hs : s ∈ J) (ht : t ∈ J) : ‖ψ t‖ = ‖ψ s‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (ψ t), norm_eq_sqrt_re_inner (𝕜 := ℂ) (ψ s),
    W.inner_eq h h hs ht]

/-- Uniqueness against arbitrary competitors, with no extra regularity hypotheses. -/
theorem Window.unique (W : Window H J) (h : Solves κ H J ψ) (g : Solves κ H J φ)
    (hs : s ∈ J) (he : ψ s = φ s) : EqOn ψ φ J := by
  intro t ht
  have e := W.norm_eq (h.sub g) hs ht
  simp only [Pi.sub_apply, he, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at e
  exact e

#print axioms window_of_smooth
#print axioms solves_iff_coordinates
#print axioms Window.inner_eq
#print axioms Window.unique
end ADM.Quantum.ScaleQuantum
