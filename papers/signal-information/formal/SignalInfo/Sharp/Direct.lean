import SignalInfo.Sharp.DirectData
import SignalInfo.Sharp.Moment
import SignalInfo.Sharp.Observable

/-! Appendix B. Direct proofs by a single polar observable.
Neither proof uses a graph comparison or an optimizer. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- The coefficients are the square roots of the prior. Each signal
contributes one unnormalized block of the reference. -/
theorem directInformation (hn : 2 ≤ n) (R : Ensemble n E)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    chi₀ R hp ≤ h n (collision p + cross p R) := by
  apply priorLimit R hp sp
  intro u hu su
  let v i := Real.sqrt (u i)
  have vs (i) : v i ^ 2 = u i := Real.sq_sqrt (hu i).le
  obtain ⟨T,k,kt,d,e,f⟩ := polarObservable (R.density_pos u) (v := v)
    (fun _ => Real.sqrt_nonneg _) (by simp only [vs,su])
  simp only [vs] at d e
  unfold v at f
  rw [signalTest R hu] at f
  have r := jointRange R (fun i => (hu i).le) su
  let q (z : Fin n × E) := R.weights z.1 z.2
  have supp (z : Fin n × E) (zero : q z = 0) : R.density u z z = 0 := by
    rw [R.diagonal hu,show R.weights z.1 z.2 = 0 from zero,mul_zero,Complex.ofReal_zero]
  have sq : ∑ i, q i = (n:ℝ) * 1 := by simp [Fintype.sum_prod_type,q,R.normalized]
  have w := momentEntropy hn (R.density_pos u) (R.mass hu su) k kt q
    (fun _ => R.wt _ _) supp one_pos sq (signalTrace R su d) (signalTrace R su e).le
    ⟨(collisionMin su).trans (le_add_of_nonneg_right r.1),r.2⟩ f.ge
  rw [R.split hu]
  simpa only [Fintype.sum_prod_type,q,R.diagonal hu,Complex.ofReal_re,Finset.mul_sum,
    mul_assoc,Real.log_one,add_zero] using w

/-- Use uniform coefficients and the pinched state itself as reference.
The direct proof needs no perturbation, even when a whole block vanishes. -/
theorem directDephasing (hn : 2 ≤ n) (ℓ : E → Fin n)
    {X : CMat E} (x : X.PosSemidef) (tx : X.trace = 1) :
    blockMass ℓ X ∈ Set.Icc 0 ((n:ℝ)-1) ∧
    Real.log n - h n ((1+blockMass ℓ X)/n) ≤
      vNEntropy (dephasePos ℓ x).isHermitian - vNEntropy x.isHermitian := by
  obtain ⟨Y,y,ty,b,gap⟩ := padBlocks ℓ x tx
  let z := 1 / (n:ℝ)
  have hz : 0 < z := div_pos one_pos cardPos
  have nz : (n:ℝ)*z = 1 := by unfold z; field_simp [cardPos.ne']
  have vs : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  obtain ⟨T,k,kt,d,e,f⟩ := polarObservable y (v := fun _ => Real.sqrt z)
    (fun _ => Real.sqrt_nonneg _) (by simp [vs,nz])
  simp only [vs] at d e
  have mass : offMass Y = blockMass ℓ X := by simp only [offMass,blockMass,b]
  have a : (Y * T).trace.re = (1+blockMass ℓ X)/n := by
    rw [f]
    simp only [← sq,vs,← Finset.mul_sum,polarTotal y ty,mass,z]
    ring
  have u := a.ge.trans (momentLe y ty k kt)
  have nn := blockNonneg ℓ X
  refine ⟨⟨nn,by linarith [(div_le_iff₀ cardPos).mp u]⟩,?_⟩
  obtain ⟨V,q,hq,sq,ref,diag,ent⟩ := pinchedBasis y ty
  have w := momentEntropyBasis hn y ty k kt V q hq
    (fun i h => by rw [diag,h,Complex.ofReal_zero]) hz (sq.trans nz.symm)
    (by rw [ref]; exact dephaseTrace ty d) (by rw [ref]; exact (dephaseTrace ty e).le)
    ⟨div_le_div_of_nonneg_right (by linarith) cardPos.le,u⟩ a.ge
  simp only [diag,Complex.ofReal_re,z,Real.log_div one_ne_zero cardPos.ne',Real.log_one] at w
  rw [← gap,ent]
  linarith

end SignalRead.Sharp
