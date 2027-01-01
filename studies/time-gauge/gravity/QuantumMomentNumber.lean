import QuantumMomentKernel

/-! # Coherent quantization of finite weighted sums of squared moduli -/
noncomputable section
namespace ADM.Quantum.Bargmann
open scoped ContDiff

variable {ι : Type} [Fintype ι]

/-- The same exponential prefactor as for the scale Hamiltonian. -/
def coherentNumber (a : ι → ℝ) (x : Phase ι) : ℂ :=
  ↑(Real.exp (∑ i, Complex.normSq (x.2 i)) * ∑ i, a i * Complex.normSq (x.2 i))

variable [DecidableEq ι]

private theorem coherentNumber_eq (a : ι → ℝ) :
    coherentNumber a = fun x => ∑ i, (a i : ℂ) * euler (i,true) coherentUnit x := by
  funext x
  simp only [coherentNumber, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    euler_coherentUnit, coherentUnit]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem coherentNumber_smooth (a : ι → ℝ) : ContDiff ℝ ∞ (coherentNumber a) := by
  classical
  rw [coherentNumber_eq]
  exact ContDiff.sum fun i _ => contDiff_const.mul (euler_smooth _ coherentUnit_smooth)

private theorem weighted_counts (a : ι → ℝ) (μ : Multiset ι) :
    (μ.map a).sum = ∑ i, (μ.count i : ℝ) * a i := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp [Multiset.count_eq_zero_of_notMem (show i ∉ μ by simpa using hi)]

theorem jet_coherentNumber (a : ι → ℝ) (w : List (Label ι)) (s : ℝ) :
    jet w (coherentNumber a) (origin s) =
      (((wordOcc true w).map a).sum : ℂ) * jet w coherentUnit (origin s) := by
  have hs (i : ι) := euler_smooth (i,true) coherentUnit_smooth
  rw [coherentNumber_eq, jet_finset_sum w Finset.univ
    (fun i x => (a i : ℂ) * euler (i,true) coherentUnit x)
    (fun i _ => contDiffAt_const.mul (contDiffAt_infty.mp (hs i).contDiffAt _)),
    weighted_counts, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jet_const_mul _ _ (hs i).contDiffAt, jet_euler _ _ _ coherentUnit_smooth,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- Exact diagonal entries with all multiplicities, including zero on the vacuum.
No occupation cutoff or neutrality restriction enters the identity. -/
theorem entry_coherentNumber (a : ι → ℝ) (μ ν : Multiset ι) (s : ℝ) :
    entry (coherentNumber a) s μ ν = if μ = ν then ((μ.map a).sum : ℂ) else 0 := by
  rw [entry, jet_coherentNumber, mul_div_assoc, ← entry, entry_coherentUnit]
  simp only [wordOcc_labels, ↓reduceIte]
  split <;> simp

#print axioms coherentNumber_smooth
#print axioms jet_coherentNumber
#print axioms entry_coherentNumber
end ADM.Quantum.Bargmann
