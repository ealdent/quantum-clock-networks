import ModularTime.AreaMarkMean

/-! Necessary average lag bound for any finite decision preserving
the Gram products with a common positive lower bound on the
overlap of the additional observation amplitudes. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Matrix Finset
open scoped ComplexOrder MatrixOrder InnerProductSpace
set_option maxHeartbeats 1300000

variable {I K S T E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [Fintype S] [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {B : T → S → Matrix I I ℂ} {a : T → ℝ} {θ : T → S → ℝ}
  {u v : K → I} {k q : ℝ}

def guess (d : T × I) : I := d.2

omit [Nonempty I] in
theorem measured_pair (w : T × I → I → E)
    (hn : ∀ i, ∑ d, ‖w d i‖^2 = 1)
    (i j : I) (hij : i ≠ j)
    (hobs : ∀ l, q*‖finalEntry B θ k i j l‖ ≤
      ‖∑ y : I, ⟪w (l,y) i,w (l,y) j⟫_ℂ‖) :
    q * (∑ l, ‖finalEntry B θ k i j l‖) ≤
      √(error guess w i) + √(error guess w j) := by
  refine le_trans ?_ (pair_error guess w hn hij)
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum (fun l _ => (hobs l).trans (norm_sum_le _ _))

theorem clock_obstruction (ha : ∀ l s, allowed (a l) (θ l s))
    (hb : ∀ l s, (B l s).PosSemidef) (hk : 0 ≤ k) (hq : 0 < q)
    (hu : Function.Injective u) (hv : Function.Injective v) (hneq : ∀ i, u i ≠ v i)
    (w : T × I → I → E) (hn : ∀ i, ∑ d, ‖w d i‖^2 = 1)
    (hobs : ∀ i l, q*‖finalEntry B θ k (u i) (v i) l‖ ≤
      ‖∑ y : I, ⟪w (l,y) (u i),w (l,y) (v i)⟫_ℂ‖) :
    average (Fintype.card I) (fun i => ‖initial B (u i) (v i)‖) ≤
      2/q * √(average (Fintype.card I) (error guess w)) +
        k/4 * average (Fintype.card I) (cost B a θ) := by
  exact mean_obstruction hu hv (error_nonneg guess w) (cost_positive ha hb) hk hq
    (fun i => entry_cost ha hb hk (u i) (v i))
    (fun i => measured_pair w hn (u i) (v i) (hneq i) (hobs i))

def firstMark (m k : ℕ) (i : Fin (m-k)) : Fin m := ⟨i.val,by omega⟩

def laterMark (m k : ℕ) (i : Fin (m-k)) : Fin m := ⟨i.val+k,by omega⟩

theorem firstMark_injective (m k : ℕ) : Function.Injective (firstMark m k) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val m) h)

theorem laterMark_injective (m k : ℕ) : Function.Injective (laterMark m k) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h : i.val+k = j.val+k))

theorem lag_obstruction {m n : ℕ} [NeZero m] (hn : 0 < n)
    {R : T → S → Matrix (Fin m) (Fin m) ℂ}
    (ha : ∀ l s, allowed (a l) (θ l s)) (hb : ∀ l s, (R l s).PosSemidef) (hq : 0 < q)
    (w : T × Fin m → Fin m → E) (hw : ∀ i, ∑ d, ‖w d i‖^2 = 1)
    (hobs : ∀ i l, q*‖finalEntry R θ n (firstMark m n i) (laterMark m n i) l‖ ≤
      ‖∑ y : Fin m, ⟪w (l,y) (firstMark m n i),w (l,y) (laterMark m n i)⟫_ℂ‖) :
    average m (fun i => ‖initial R (firstMark m n i) (laterMark m n i)‖) ≤
      2/q * √(average m (error guess w)) + n/4 * average m (cost R a θ) := by
  have hd (i : Fin (m-n)) : firstMark m n i ≠ laterMark m n i := by
    intro he
    have hh : i.val = i.val+n := congrArg (@Fin.val m) he
    omega
  simpa only [Fintype.card_fin] using clock_obstruction ha hb (Nat.cast_nonneg n) hq
    (firstMark_injective m n) (laterMark_injective m n) hd w hw hobs

end ModularTime.Gowdy.HistoryReader.Marks
