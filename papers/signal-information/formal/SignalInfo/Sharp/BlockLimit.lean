import SignalInfo.Sharp.BlockPositive
import SignalInfo.Sharp.Prior

/-! A trace-one perturbation fills empty blocks. Only the scalar Gram matrices,
of fixed size equal to the number of blocks, require a compactness argument. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension Filter Topology
open SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Trace-one real positive semidefinite matrices are sequentially compact.
Use a bounded factor so positivity of the limit is automatic. -/
theorem gramSubsequence {G : ℕ → RMat (Fin n)} (g : ∀ k, (G k).PosSemidef)
    (t : ∀ k, (G k).trace = 1) :
    ∃ (H : RMat (Fin n)) (φ : ℕ → ℕ), H.PosSemidef ∧ H.trace = 1 ∧
      StrictMono φ ∧ Tendsto (fun k => G (φ k)) atTop (𝓝 H) := by
  choose V h using fun k => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (g k).nonneg
  have eq (k) : G k = (V k)ᴴ * V k := h k
  let box : Set (RMat (Fin n)) := Set.pi Set.univ fun _ =>
    Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have c : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have b (k) : V k ∈ box := by
    intro i _ j _
    have e := t k
    rw [eq] at e
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial,
      ← sq] at e
    have d : V k i j ^ 2 ≤ 1 := (single_le_sum (f := fun l => V k l j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      ((single_le_sum (f := fun r => ∑ l, V k l r ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq e)
    exact ⟨by nlinarith,by nlinarith⟩
  obtain ⟨A,_,φ,inc,l⟩ := c.tendsto_subseq b
  have y : Tendsto (fun k => G (φ k)) atTop (𝓝 (Aᴴ * A)) := by
    simp only [eq]
    exact ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).tendsto A).comp l
  refine ⟨_,φ,posSemidef_conjTranspose_mul_self A,?_,inc,y⟩
  exact tendsto_nhds_unique ((continuous_id.matrix_trace.tendsto _).comp y)
    (by simp only [Function.comp_def,id_eq,t]; exact tendsto_const_nhds)

variable {Y : CMat (Fin n × E)}

private def perturb (Y : CMat (Fin n × E)) (u : ℝ) : CMat (Fin n × E) :=
  (u / Fintype.card (Fin n × E) : ℝ) • (1 : CMat (Fin n × E)) + (1 - u) • Y

private theorem perturbMass {u : ℝ} (h : u ≤ 1) :
    offMass (perturb Y u) = (1 - u) * offMass Y := by
  have e (i j : Fin n) (ne : i ≠ j) : blk (perturb Y u) i j = (1 - u) • blk Y i j := by
    ext a b
    simp [perturb,blk,Matrix.smul_apply,ne]
  rw [offMass,offMass,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases ne : i = j
  · simp [ne]
  rw [if_neg ne,if_neg ne,e i j ne,normScale (sub_nonneg.mpr h)]

variable [NeZero n] [Nonempty E]

private theorem perturbDef (a : Y.PosSemidef) {u : ℝ} (lo : 0 < u) (hi : u ≤ 1) :
    (perturb Y u).PosDef :=
  (PosDef.one.smul (div_pos lo (by positivity : (0:ℝ) < Fintype.card (Fin n × E)))).add_posSemidef
    (a.smul (sub_nonneg.mpr hi))

private theorem perturbTrace (tr : Y.trace = 1) (u : ℝ) : (perturb Y u).trace = 1 := by
  have h : (Fintype.card (Fin n × E) : ℂ) ≠ 0 := by positivity
  rw [perturb,trace_add,trace_smul,trace_smul,tr,trace_one,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ h,Complex.ofReal_sub,
    Complex.ofReal_one,mul_one,add_sub_cancel]

theorem gramGapSeq {G : ℕ → RMat (Fin n)} {H : RMat (Fin n)}
    (g : ∀ k, (G k).PosSemidef) (t : ∀ k, (G k).trace = 1)
    (h : H.PosSemidef) (tr : H.trace = 1) (l : Tendsto G atTop (𝓝 H)) :
    Tendsto (fun k => -(∑ i, G k i i * Real.log (G k i i)) - seriesEntropy (G k))
      atTop (𝓝 (-(∑ i, H i i * Real.log (H i i)) - seriesEntropy H)) := by
  have c : Continuous (toComplex : RMat (Fin n) → CMat (Fin n)) := by
    apply continuous_matrix
    exact fun i j => Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  have e := entropySeq (toComplex_posSemidef h) (fun k => toComplex_posSemidef (g k))
    ((c.tendsto _).comp l)
  rw [seriesEntropy_eq_vNEntropy h tr]
  simp_rw [fun k => seriesEntropy_eq_vNEntropy (g k) (t k)]
  refine Tendsto.sub (Tendsto.neg (tendsto_finset_sum _ fun i _ => ?_)) e
  exact (Real.continuous_mul_log.tendsto _).comp
    (((continuous_id.matrix_elem i i).tendsto _).comp l)

/-- Approximate by adding a uniform state. The off-diagonal blocks all scale
by the same number, including blocks incident to zero-mass labels. -/
theorem limitBlocks (a : Y.PosSemidef) (tr : Y.trace = 1) :
    ∃ G : RMat (Fin n), G.PosSemidef ∧ G.trace = 1 ∧
      (∀ i j, 0 ≤ G i j) ∧ 1 + offMass Y ≤ ∑ i, ∑ j, G i j ∧
      -(∑ i, G i i * Real.log (G i i)) - seriesEntropy G ≤
        vNEntropy (dephasePos Prod.fst a).isHermitian - vNEntropy a.isHermitian := by
  let u (k : ℕ) := 1 / ((k:ℝ) + 1)
  let A (k : ℕ) := perturb Y (u k)
  have hi (k : ℕ) : u k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    simp
  have b (k : ℕ) : (A k).PosDef :=
    perturbDef a (by unfold u; positivity) (hi k)
  choose G g t nn m d using fun k => positiveBlocks (b k).posSemidef
    (perturbTrace tr (u k)) fun i => (Complex.pos_iff.mp (blockDef (b k) i).trace_pos).1
  obtain ⟨H,φ,h,r,inc,l⟩ := gramSubsequence g t
  have entry (i j : Fin n) : Tendsto (fun k => G (φ k) i j) atTop (𝓝 (H i j)) :=
    ((continuous_id.matrix_elem i j).tendsto H).comp l
  refine ⟨H,h,r,fun i j => ge_of_tendsto' (entry i j) (fun k => nn _ i j),?_,?_⟩
  · have f : Continuous (fun z : ℝ => 1 + (1 - z) * offMass Y) := by fun_prop
    have v : Tendsto (fun k => 1 + offMass (A (φ k))) atTop (𝓝 (1 + offMass Y)) := by
      have lim := (f.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop)
      simp only [A,fun k => perturbMass (Y := Y) (hi k)]
      simpa only [Function.comp_def,sub_zero,one_mul] using lim
    exact le_of_tendsto_of_tendsto' v
      (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => entry i j) (fun k => m (φ k))
  · have v : Continuous (perturb Y) := by unfold perturb; fun_prop
    have lim : Tendsto (fun k => A (φ k)) atTop (𝓝 Y) := by
      simpa only [Function.comp_def,A,u,perturb,zero_div,zero_smul,sub_zero,one_smul,zero_add] using
        (v.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop)
    have c : Continuous (dephase (Prod.fst : Fin n × E → Fin n)) := by
      apply continuous_matrix
      intro i j
      simp only [dephase,of_apply]
      split <;> fun_prop
    exact le_of_tendsto_of_tendsto'
      (gramGapSeq (fun k => g (φ k)) (fun k => t (φ k)) h r l)
      ((entropySeq (dephasePos Prod.fst a)
        (fun k => dephasePos Prod.fst (b (φ k)).posSemidef) ((c.tendsto Y).comp lim)).sub
        (entropySeq a (fun k => (b (φ k)).posSemidef) lim)) (fun k => d (φ k))

end SignalRead.Sharp
