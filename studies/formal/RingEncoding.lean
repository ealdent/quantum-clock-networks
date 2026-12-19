import Formal.RingBorn

/-!
From the original single-excitation probes to the word polynomial.
Before removing a common phase each word carries the product of the
phases at the occupied endpoints. All Bell values have the same
amplitude and bypass the encoding. We verify the probability at each
fixed phase, including its normalization, before averaging.
-/
noncomputable section
namespace RingEncoding
open RingStation RingGraph RingObservation RingProduct RingBorn RingAffine
open RingGram RingForest RingFourier RingCosine RingHaar RingRun RingTrace
open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {E L J K : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    [Fintype J] [Fintype K] (R : RingHaar.Ring E) (X : Links E L)

def occupied (s : Finset E) (z : E → Circle) : Circle :=
  ∏ i, if i ∈ s then z i else z (R.next i)

theorem phase (s : Finset E) (z : E → Circle) :
    occupied R s z = (∏ i, z (R.next i)) * carrier R s z := by
  have h : carrier R s z = ∏ i, if i ∈ s then edge R z i else 1 := by
    rw [Finset.prod_ite_mem,Finset.univ_inter]
    rfl
  rw [h,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases a : i ∈ s <;> simp [a,edge]

/-- The raw bra applied directly to all 2^(N+|L|) equally weighted
    computational terms of the balanced input. -/
def click (v : Rows E (Input L)) (z : E → Circle) : ℂ :=
  (↑(coeff (Finset E × Aux L)) : ℂ) *
    ∑ k : Finset E × Aux L, (occupied R k.1 z : ℂ) * ∏ i, v i (atSite R X k.1 k.2 i)

theorem amplitude (v : Rows E (Input L)) (z : E → Circle) :
    click R X v z = (↑(coeff (Finset E)) : ℂ) * (↑(∏ i, z (R.next i)) : ℂ) *
      wave R (signal (basis R X) v) z := by
  have d : coeff (Finset E × Aux L) = coeff (Finset E) * coeff (Aux L) := by
    simp only [coeff,Fintype.card_prod,Nat.cast_mul,one_div,mul_inv]
    exact Real.sqrt_mul (by positivity) _
  rw [click,d,Complex.ofReal_mul,Fintype.sum_prod_type,wave,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [phase,Circle.coe_mul,← Finset.mul_sum]
  change _ = _ * (↑(coeff (Aux L)) * (∑ f, ∏ i, v i (atSite R X s f i)) * _)
  ring

variable (e : Basis E J K)
def chance (M : States E K) (z : E → Circle) :=
  intensity e R M z / 2 ^ Fintype.card E

theorem born (v : Rows E (Input L)) (z : E → Circle) :
    ‖click R X v z‖^2 = chance R (basis R X) (RingObservation.rank v) z := by
  rw [amplitude,chance,row_power,norm_mul,norm_mul,Circle.norm_coe,mul_one,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,coeff,Real.sq_sqrt (by positivity),
    Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem nonnegative {M : States E K} (ok : Positive M) (z : E → Circle) :
    0 ≤ chance R e M z := by
  choose A h using fun p => RingGram.factor (ok p)
  have ps : (joint M).PosSemidef := by
    rw [show M = (fun p => gram (A p)) from funext h,joint_gram]
    exact posSemidef_conjTranspose_mul_self _
  have d : (reduce e M).PosSemidef :=
    (ps.submatrix e).conjTranspose_mul_mul_same (RingProduct.lift J)
  let v : Matrix (Finset E) Unit ℂ := Matrix.of fun s _ => (carrier R s z : ℂ)
  have b := diag_pos (d.conjTranspose_mul_mul_same v) ()
  rw [Matrix.mul_assoc] at b
  simp only [Matrix.mul_apply,conjTranspose_apply,v,of_apply ,
    Finset.mul_sum,← mul_assoc] at b
  exact div_nonneg b (by positivity)

omit [Fintype K] in
theorem full [DecidableEq K] [DecidableEq J] [Nonempty J] (z : E → Circle) :
    chance R e (identity E K) z = 1 := by
  have d : reduce e (identity E K) = 1 := by
    simpa only [one_smul,one_pow,identity] using reduce_mixed e (1:ℝ)
  have norm (s : Finset E) : conj (carrier R s z : ℂ) * (carrier R s z : ℂ) = 1 := by
    rw [star_square,Circle.norm_coe]; norm_num
  have n : intensity e R (identity E K) z = 2 ^ Fintype.card E := by
    simp [intensity,d,Matrix.one_apply,ite_mul,norm,Fintype.card_finset]
    exact congrArg Complex.re (show (2:ℂ)^Fintype.card E = ↑((2:ℝ)^Fintype.card E) by simp) |>.trans
      (Complex.ofReal_re _)
  rw [chance,n,div_self (by positivity)]

omit [Fintype K] in
theorem through_split {I : Type} [Fintype I] {a : E} {M : States E K} {N : I → States E K}
    (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a) (z : E → Circle) :
    ∑ i, chance R e (N i) z = chance R e M z := by
  simp only [chance,← Finset.sum_div,intensity_sum e R same sum]

omit [Fintype K] in
theorem expectation (M : States E K) (U : Report E) (j : E) :
    pay e R M U j = ∫ z, chance R e M z * cosine R (U.value j) j z ∂prior E := by
  simp only [pay,chance,div_mul_eq_mul_div,integral_div]

end RingEncoding
