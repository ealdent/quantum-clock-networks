import TorusCanonicalAutonomousGroup
/-! # A dimension bound even for nonorthogonal quantum programs -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem point_le_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ F)
    (T : F →L[ℂ] F) (ht : ∀ v, 0 ≤ (⟪v,T v⟫_ℂ).re) (x : F) (hx : ‖x‖ = 1) :
    (⟪x,T x⟫_ℂ).re ≤ ∑ j, (⟪b j,T (b j)⟫_ℂ).re := by
  let u (i : ι) := ⟪x,b i⟫_ℂ • x
  have hm : (∑ i, (⟪b i,T (u i)⟫_ℂ).re) = (⟪x,T x⟫_ℂ).re := by
    simp only [u,map_smul,inner_smul_right,←Complex.re_sum,b.sum_inner_mul_inner]
  have hn : (∑ i, (⟪u i,T (b i)⟫_ℂ).re) = (⟪x,T x⟫_ℂ).re := by
    rw [←Complex.re_sum]
    have he : (∑ i, ⟪b i,x⟫_ℂ • b i) = x := by simpa only [b.repr_apply_apply] using b.sum_repr x
    simp only [u,inner_smul_left,inner_conj_symm]
    have hh := congrArg (fun v => ⟪x,T v⟫_ℂ) he
    simpa only [map_sum,map_smul,inner_sum,inner_smul_right] using congrArg Complex.re hh
  have hk : (∑ i, (⟪u i,T (u i)⟫_ℂ).re) = (⟪x,T x⟫_ℂ).re := by
    have hc (z : ℂ) : z * conj z = (‖z‖:ℂ)^2 := (mul_comm _ _).trans (Complex.conj_mul' z)
    simp only [u,map_smul,inner_smul_left,inner_smul_right,←mul_assoc,
      hc,← Complex.ofReal_pow,Complex.re_ofReal_mul,←Finset.sum_mul,
      b.sum_sq_norm_inner_left,hx,one_pow,one_mul]
  have hv : 0 ≤ ∑ i, (⟪b i-u i,T (b i-u i)⟫_ℂ).re :=
    Finset.sum_nonneg fun i _ => ht _
  simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,Finset.sum_sub_distrib,
    hm,hn,hk] at hv
  linarith

open scoped Classical

/-- Every phase dependence must be carried by the input program. A shared
reader may include any fixed additional environment and all its evolution,
compressed to the program by pulling the output effects back. -/
theorem capacity {ι τ : Type} [Fintype ι] [Fintype τ]
    (accept : ι → τ → Prop) (hu : ∀ i j o, accept i o → accept j o → i = j)
    (T : τ → F →L[ℂ] F) (ht : ∀ o v, 0 ≤ (⟪v,T o v⟫_ℂ).re)
    (hm : ∀ v, ∑ o, (⟪v,T o v⟫_ℂ).re ≤ ‖v‖^2)
    (x : ι → F) (hx : ∀ i, ‖x i‖ = 1) {p : ℝ}
    (hp : ∀ i, p ≤ ∑ o, if accept i o then (⟪x i,T o (x i)⟫_ℂ).re else 0) :
    (Fintype.card ι : ℝ) * p ≤ Module.finrank ℂ F := by
  let b := stdOrthonormalBasis ℂ F
  have he (o : τ) : ∑ i, (if accept i o then (⟪x i,T o (x i)⟫_ℂ).re else 0) ≤
      ∑ j, (⟪b j,T o (b j)⟫_ℂ).re := by
    by_cases hs : ∃ i, accept i o
    · obtain ⟨i,hi⟩ := hs
      rw [Finset.sum_eq_single i]
      · rw [if_pos hi]
        exact point_le_sum b _ (ht o) _ (hx i)
      · exact fun j _ hj => if_neg fun h => hj (hu j i o h hi)
      simp
    push Not at hs
    simp only [hs,if_false,Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => ht _ _
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hp i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm] at h
  refine h.trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ => hm (b j)) ?_
  simp [b.norm_eq_one]

#print axioms point_le_sum
#print axioms capacity

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
