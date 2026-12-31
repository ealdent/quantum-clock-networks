import SplitLimitModes
import SplitLimitCoeff
import Mathlib.Analysis.Complex.Basic

/-!
Extraction on finite mode labels. Matching real symbols on the probe family
determines every coefficient after fixed complex polynomial substitutions.
The mode labels need only lie inside the cutoff eventually.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {σ τ κ I : Type}

private theorem eval_sum (S : Finset I) (w : I → MvPolynomial σ ℝ) (a : I → ℝ) (z : σ → ℝ) :
    MvPolynomial.eval z (∑ i ∈ S, a i • w i) =
      ∑ i ∈ S, a i * MvPolynomial.eval z (w i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]

variable [Fintype κ] [DecidableEq κ] [Fintype σ]

theorem Tree.probe_polys (t : Tree κ) (x : κ × Bool → R) (v : σ → κ × Bool → R) :
    ∃ (P : ℕ → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ),
      (∀ n z, MvPolynomial.eval z (P n) = t.grid n (restrict n (probe x v z))) ∧
      (∀ z, MvPolynomial.eval z Q = t.continuum (probe x v z)) := by
  obtain ⟨I,S,w,a,b,_,h,k⟩ := t.probe_decompose x v
  refine ⟨fun n => ∑ i ∈ S, a n i • w i, ∑ i ∈ S, b i • w i, ?_, ?_⟩
  · intro n z
    exact (eval_sum S w (a n) z).trans (h n z).symm
  · intro z
    exact (eval_sum S w b z).trans (k z).symm

variable {α V : Type} {l : Filter α} {m : α → ℕ}

/-- Every fixed real-linear extraction converges. The polynomials themselves
can be supplied by a separate construction. Only agreement on real labels
is required, and only eventually along the refinement filter. -/
theorem Tree.probe_limit [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] (t : Tree κ)
    (x : κ × Bool → R) (v : σ → κ × Bool → R) (hm : Tendsto m l atTop)
    {P : α → MvPolynomial σ ℝ} {Q : MvPolynomial σ ℝ}
    (hP : ∀ᶠ n in l, ∀ z, MvPolynomial.eval z (P n) =
      t.grid (m n) (restrict (m n) (probe x v z)))
    (hQ : ∀ z, MvPolynomial.eval z Q = t.continuum (probe x v z))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] V) :
    Tendsto (fun n => L (P n)) l (𝓝 (L Q)) := by
  obtain ⟨I,S,w,a,b,ha,h,k⟩ := t.probe_decompose x v
  have he : Q = ∑ i ∈ S, b i • w i := real_poly_ext fun z =>
    (hQ z).trans ((k z).trans (eval_sum S w b z).symm)
  rw [he, map_sum]
  simp only [map_smul]
  have ht := tendsto_finset_sum (f := fun i n => a (m n) i • L (w i))
    (a := fun i => b i • L (w i)) S (fun i _ => ((ha i).comp hm).smul_const (L (w i)))
  refine ht.congr' ?_
  filter_upwards [hP] with n hn
  have hp : P n = ∑ i ∈ S, a (m n) i • w i := real_poly_ext fun z =>
    (hn z).trans ((h (m n) z).trans (eval_sum S w (a (m n)) z).symm)
  simp only [hp, map_sum, map_smul]

theorem Tree.coeff_limit (t : Tree κ) (x : κ × Bool → R) (v : σ → κ × Bool → R)
    (hm : Tendsto m l atTop) {P : α → MvPolynomial σ ℝ} {Q : MvPolynomial σ ℝ}
    (hP : ∀ᶠ n in l, ∀ z, MvPolynomial.eval z (P n) =
      t.grid (m n) (restrict (m n) (probe x v z)))
    (hQ : ∀ z, MvPolynomial.eval z Q = t.continuum (probe x v z))
    (d : σ →₀ ℕ) :
    Tendsto (fun n => MvPolynomial.coeff d (P n)) l (𝓝 (MvPolynomial.coeff d Q)) :=
  t.probe_limit x v hm hP hQ (MvPolynomial.lcoeff ℝ d)

/-- Substitute creation and annihilation labels, or any other fixed complex
polynomial change of variables, then take a specified coefficient. -/
theorem Tree.complex_coeff_limit (t : Tree κ) (x : κ × Bool → R) (v : σ → κ × Bool → R)
    (hm : Tendsto m l atTop) {P : α → MvPolynomial σ ℝ} {Q : MvPolynomial σ ℝ}
    (hP : ∀ᶠ n in l, ∀ z, MvPolynomial.eval z (P n) =
      t.grid (m n) (restrict (m n) (probe x v z)))
    (hQ : ∀ z, MvPolynomial.eval z Q = t.continuum (probe x v z))
    (Z : σ → MvPolynomial τ ℂ) (d : τ →₀ ℕ) :
    Tendsto (fun n => MvPolynomial.coeff d (MvPolynomial.aeval Z (P n))) l
      (𝓝 (MvPolynomial.coeff d (MvPolynomial.aeval Z Q))) :=
  t.probe_limit x v hm hP hQ
    (((MvPolynomial.lcoeff ℂ d).restrictScalars ℝ).comp (MvPolynomial.aeval Z).toLinearMap)

#print axioms Tree.probe_polys
#print axioms Tree.probe_limit
#print axioms Tree.coeff_limit
#print axioms Tree.complex_coeff_limit

end ADM.SplitLimit
