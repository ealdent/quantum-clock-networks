import SplitWickDomainEscape

/-! # Polarization at infinity and the two carrier waves -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open MvPolynomial in
private def poly10 (a : ℕ → ℝ) : MvPolynomial Unit ℂ :=
  ∑ j ∈ Finset.range 11, (a j:ℂ) • X () ^ j

open MvPolynomial in
private theorem extract_decay (a : ℕ → ℕ → ℝ)
    (h : ∀ t : ℝ, Tendsto (fun n => ∑ j ∈ Finset.range 11, a n j * t^j) atTop (𝓝 0))
    (k : ℕ) (hk : k ≤ 10) : Tendsto (fun n => a n k) atTop (𝓝 0) := by
  let p : ℕ → Space Unit 10 := fun n => ⟨poly10 (a n),by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply totalDegree_finsetSum_le
    intro j hj
    exact (totalDegree_smul_le _ _).trans ((totalDegree_X_pow _ _).le.trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))⟩
  have hr (x : Unit → ℝ) : Tendsto (fun n => observe 10 x (p n)) atTop (𝓝 0) := by
    change Tendsto (fun n => aeval (R:=ℂ) (fun i => (x i:ℂ)) (poly10 (a n))) _ _
    simpa only [poly10,map_sum,map_smul,map_pow,aeval_X,smul_eq_mul,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] using (h (x ())).ofReal
  obtain ⟨Q,hQ,hlim⟩ := bounded_limit p (fun _ => 0) hr
  have h0 : Q.val = 0 := real_ext (fun x => (hQ x).trans (map_zero _).symm)
  let φ := (lcoeff ℂ (Finsupp.single () k)).comp (restrictTotalDegree Unit ℂ 10).subtype
  have ht := hlim φ
  change Tendsto (fun n => coeff (Finsupp.single () k) (poly10 (a n))) atTop
    (𝓝 (coeff (Finsupp.single () k) Q.val)) at ht
  rw [h0,coeff_zero] at ht
  apply Filter.tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [poly10,coeff_sum,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp [coeff_X_pow]
  intro j _ hj
  simp [coeff_X_pow,hj]

private theorem mixed_decay (g u v : ℕ → R)
    (h : ∀ t : ℝ, Tendsto (fun n => avg (g n * (t • u n + v n)^10)) atTop (𝓝 0))
    (k : ℕ) (hk : k ≤ 10) :
    Tendsto (fun n => avg (g n * (u n ^ k * v n ^ (10-k)))) atTop (𝓝 0) := by
  let a : ℕ → ℕ → ℝ := fun n j => (Nat.choose 10 j:ℝ) * avg (g n * (u n^j * v n^(10-j)))
  have he (t : ℝ) : Tendsto (fun n => ∑ j ∈ Finset.range 11, a n j * t^j) atTop (𝓝 0) := by
    refine (h t).congr' (Eventually.of_forall fun n => ?_)
    rw [add_pow,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx : g n * ((t • u n)^j * v n^(10-j) * (Nat.choose 10 j : R)) =
        ((Nat.choose 10 j:ℝ)*t^j) • (g n * (u n^j*v n^(10-j))) := by
      apply eval_ext
      intro x
      simp only [map_mul,map_smul,smul_eq_mul,map_pow,map_natCast]
      ring
    rw [hx,map_smul,smul_eq_mul]
    unfold a
    ring
  have hpos : (Nat.choose 10 k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simpa only [a,←mul_assoc,inv_mul_cancel₀ hpos,one_mul,mul_zero] using
    (extract_decay a he k hk).const_mul ((Nat.choose 10 k:ℝ)⁻¹)

/-- Consequence of column boundedness, tested on finite high modes. -/
def Vanishes (f : R) : Prop :=
  ∀ u : ℕ → R, Escapes u → Tendsto (fun n => avg (f * u n^10)) atTop (𝓝 0)

namespace Vanishes
variable {f : R}

private theorem insert (h : Vanishes f) (g : R) (u : ℕ → R) (hu : Escapes u)
    (hgu : Escapes (fun n => g * u n)) :
    Tendsto (fun n => avg ((f*g)*u n^10)) atTop (𝓝 0) := by
  have hm := mixed_decay (fun _ => f) (fun n => g * u n) u
    (fun t => h _ ((hgu.smul t).add hu)) 1 (by decide)
  refine hm.congr' (Eventually.of_forall fun n => congrArg avg ?_)
  ring


/-- A pair of escaping unit-circle carriers can recover any fixed multiplier
if multiplying either carrier by it still gives an escaping packet. -/
theorem pair (h : Vanishes f) (g : R) (a b : ℕ → R) (ha : Escapes a) (hb : Escapes b)
    (hga : Escapes (fun n => g * a n)) (hgb : Escapes (fun n => g * b n))
    (hsq : ∀ n, a n^2 + b n^2 = 1) : avg (f*g) = 0 := by
  have hu (t : ℝ) : Tendsto (fun n => avg ((f*g) * (t • a n + b n)^10)) atTop (𝓝 0) := by
    refine h.insert g _ ((ha.smul t).add hb) ?_
    simp only [mul_add,mul_smul_comm]
    exact (hga.smul t).add hgb
  have hd := mixed_decay (fun _ => f*g) a b hu
  let term : ℕ → ℕ → ℝ :=
    fun j n => avg ((f*g) * ((a n^2)^j * (b n^2)^(5-j) * (Nat.choose 5 j:R)))
  have he : Tendsto (fun n => ∑ j ∈ Finset.range 6, term j n) atTop
      (𝓝 (∑ _ ∈ Finset.range 6, (0:ℝ))) := by
    apply tendsto_finset_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := (hd (2*j) (by omega)).const_mul (Nat.choose 5 j:ℝ)
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    unfold term
    rw [←smul_eq_mul,←map_smul]
    apply congrArg avg
    apply eval_ext
    intro x
    simp only [map_smul,smul_eq_mul,map_mul,map_pow,map_natCast,←pow_mul,
      show 2 * (5-j) = 10 - 2*j by omega]
    ring
  have hc : Tendsto (fun n => ∑ j ∈ Finset.range 6, term j n) atTop (𝓝 (avg (f*g))) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    unfold term
    dsimp only
    rw [←map_sum,←Finset.mul_sum]
    have hx := congrArg (fun x : R => x^5) (hsq n)
    dsimp only at hx
    rw [add_pow,one_pow] at hx
    rw [hx,mul_one]
  simpa only [Finset.sum_const_zero] using tendsto_nhds_unique hc he

#print axioms pair

end Vanishes
end ADM.SplitWick.Domain
