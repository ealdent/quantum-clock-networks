import SignalInfo.Extension.LogTrace

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H}

theorem traceTransfer {A : H →L[ℂ] H} (a : 0 ≤ A) {t : ℝ}
    (s : HasSum (fun i => (⟪b i,A (b i)⟫_ℂ).re) t) (e : HilbertBasis ℕ ℂ H) :
    HasSum (fun i => (⟪e i,A (e i)⟫_ℂ).re) t := by
  let T := CFC.sqrt A
  have g (x : H) : (⟪x,A x⟫_ℂ).re = ‖T x‖ ^ 2 := by
    rw [← sqrtPair a]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have u : HS b T := s.summable.congr fun i => g _
  let f (i j : ℕ) := ‖⟪e j,T (b i)⟫_ℂ‖^2
  have l : Summable (Function.uncurry f) := u.entriesSum e
  have r (i) : ∑' j, f i j = (⟪b i,A (b i)⟫_ℂ).re :=
    (parsevalSq e (T (b i))).tsum_eq.trans (g _).symm
  have d (j) : ∑' i, f i j = (⟪e j,A (e j)⟫_ℂ).re := by
    refine Eq.trans ?_ ((parsevalSq b (T (e j))).tsum_eq.trans (g _).symm)
    apply tsum_congr
    intro i
    unfold f T
    rw [← adjoint_inner_left,saRoot,norm_inner_symm]
  have k := l.prod_symm.prod.hasSum
  simp only [Function.uncurry_apply_pair,Prod.swap_prod_mk,d] at k
  convert k using 1
  rw [← s.tsum_eq,← funext d,l.tsum_comm]
  simp only [r]

def State.rebase (X : State b) (e : HilbertBasis ℕ ℂ H) : State e :=
  ⟨X.op,X.pos,traceTransfer X.pos X.mass e⟩

theorem traceRoot_rebase (X Y : State b) (e : HilbertBasis ℕ ℂ H) :
    traceRoot (X.rebase e) (Y.rebase e) = traceRoot X Y :=
  (traceRootSeries (X.rebase e) (Y.rebase e)).unique
    (traceTransfer (CFC.sqrt_nonneg _) (traceRootSeries X Y) e)

theorem regTraceSeries (X Y : State b) (r : ℝ) :
    HasSum (fun i => (⟪b i,(cfc (resolventLog r) X.op - cfc (resolventLog r) Y.op)
      (X.op (b i))⟫_ℂ).re) (regTrace X Y r) := by
  have u (T : H →L[ℂ] H) : HasSum (fun i => (⟪b i,T (X.op (b i))⟫_ℂ).re)
      (diagTrace b (T * X.op)) := by
    apply Summable.hasSum
    have s := (traceSwap (X.hs.left T) X.hs).summable
    refine s.congr fun i => ?_
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (CFC.sqrt X.op),
      CFC.sqrt_mul_sqrt_self _ X.pos]
  simpa only [regTrace,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] using
    (u (cfc (resolventLog r) X.op)).sub (u (cfc (resolventLog r) Y.op))

end SignalRead.Extension
