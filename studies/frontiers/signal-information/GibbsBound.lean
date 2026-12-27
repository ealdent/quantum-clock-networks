import Frontiers.signal_information.extensions.Measured

/-! A Gibbs bound with a diagonal reference, including zero entries.
The proof uses the measured relative entropy inequality and requires
no assumption about commuting operators. -/
namespace SignalRead
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator ComplexOrder
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem exponential (z : N → ℝ) : exp ℝ (D z) = D (fun i => Real.exp (z i)) := by
  have e (x : ℝ) : exp ℝ (x:ℂ) = (Real.exp x:ℂ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (map_exp ℝ Complex.ofRealHom Complex.continuous_ofReal x).symm
  let v := fun i => (z i:ℂ)
  have p : exp ℝ v = fun i => (Real.exp (z i):ℂ) := by
    funext i
    exact (map_exp ℝ (Pi.evalRingHom (fun _ : N => ℂ) i) (continuous_apply i) v).trans (e _)
  have a : exp ℝ (diagonal v) = diagonal (exp ℝ v) := by
    simp_rw [exp_eq_tsum,diagonal_pow,← diagonal_smul,← diagonal_tsum]
  exact a.trans (congrArg Matrix.diagonal p)

theorem spec {X : CMat N} (h : X.IsHermitian) :
    X = h.eigenvectorUnitary.val * D h.eigenvalues * h.eigenvectorUnitary.valᴴ :=
  h.spectral_theorem

theorem exp_spec {X : CMat N} (h : X.IsHermitian) :
    exp ℝ X = h.eigenvectorUnitary.val * D (fun i => Real.exp (h.eigenvalues i)) *
      h.eigenvectorUnitary.valᴴ := by
  let V := h.eigenvectorUnitary
  let u : (CMat N)ˣ := ⟨V.val,V.valᴴ,right V,left V⟩
  have a := exp_units_conj ℝ u (D h.eigenvalues)
  rw [exponential] at a
  conv_lhs => rw [spec h]
  exact a

theorem spectrum_sum {X : CMat N} (h : X.IsHermitian) (tr : X.trace = 1) :
    ∑ i, h.eigenvalues i = 1 := by
  rw [h.trace_eq_sum_eigenvalues] at tr
  simpa using congrArg Complex.re tr

theorem pin (A : CMat N) (V : Frame N) (x : N → ℝ) :
    (A * (V.val * D x * V.valᴴ)).trace.re =
      ∑ i, ((V.valᴴ * A * V.val) i i).re * x i := by
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,D,mul_diagonal,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem tilt {X T : CMat N} (h : X.IsHermitian) (k : T.IsHermitian) :
    (X * T).trace.re =
      ∑ i, row (k.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val) h.eigenvalues i *
        k.eigenvalues i := by
  conv_lhs => rw [spec k,pin]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [spec h]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ k.eigenvectorUnitary.val]
  rw [← Complex.ofReal_re (row _ _ _),← row_at,conjTranspose_mul,conjTranspose_conjTranspose]

theorem emission {T : CMat N} (k : T.IsHermitian) (q : N → ℝ) :
    ∑ j, q j * (exp ℝ T j j).re =
      ∑ i, row k.eigenvectorUnitary.valᴴ q i * Real.exp (k.eigenvalues i) := by
  simp only [exp_spec k,row_at,Complex.ofReal_re]
  exact sum_move _ _ _

/-- Entropy plus the reference log expectation and a Hermitian test
is at most the log of its reference-weighted partition function. -/
theorem gibbs {X T : CMat N} (ps : X.PosSemidef) (tr : X.trace = 1)
    (k : T.IsHermitian) (q : N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (s : ∀ j, q j = 0 → X j j = 0) {L : ℝ} (pos : 0 < L)
    (bound : ∑ j, q j * (exp ℝ T j j).re ≤ L) :
    vNEntropy ps.isHermitian + (∑ j, (X j j).re * Real.log (q j)) +
      (X * T).trace.re ≤ Real.log L := by
  let U := ps.isHermitian.eigenvectorUnitary
  let V := k.eigenvectorUnitary
  let x := ps.isHermitian.eigenvalues
  have hx : ∀ i, 0 ≤ x i := ps.eigenvalues_nonneg
  have diag (j : N) : (X j j).re = row U.val x j := by
    conv_lhs => rw [spec ps.isHermitian,row_at,Complex.ofReal_re]
  have supp (j : N) (z : q j = 0) : row U.val x j = 0 := by rw [← diag j,s j z,Complex.zero_re]
  have cmp := measured U V hx hq supp
  let W : Frame N := star V * U
  have sum : ∑ i, row W.val x i = 1 := (row_total W x).trans (spectrum_sum _ tr)
  rw [emission k q] at bound
  have g := variational (row_ge W.val hx) (row_ge V.valᴴ hq) sum
    (support U V hx hq supp) k.eigenvalues pos bound
  simp_rw [diag,tilt ps.isHermitian k]
  unfold vNEntropy
  change - (∑ i, x i * Real.log (x i)) + (∑ j, row U.val x j * Real.log (q j)) +
    (∑ i, row W.val x i * k.eigenvalues i) ≤ _
  change (∑ k, rel (row W.val x k) (row V.valᴴ q k)) ≤ _ at cmp
  linarith only [g,cmp]

end
end SignalRead
