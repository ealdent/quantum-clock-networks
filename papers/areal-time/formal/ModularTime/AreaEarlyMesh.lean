import ModularTime.AreaEarlyInformation

/-! Convert samples at j t, j = 1,...,N, into an integral of
right endpoint values. Handles the moving cutoff explicitly. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1350000

def node (t x : ℝ) : ℝ := (⌈x/t⌉₊ : ℝ)*t
def stair (f : ℝ → ℝ) (t : ℝ) (N : ℕ) :=
    (Iic (N*t)).indicator (fun x => f (node t x))
def sample (f : ℝ → ℝ) (t : ℝ) (N : ℕ) :=
    t * ∑ j ∈ Finset.range N, f ((↑j+1)*t)

theorem node_near {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    x ≤ node t x ∧ node t x ≤ x+t := by
  refine ⟨(div_le_iff₀ ht).mp (Nat.le_ceil _),?_⟩
  apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos hx ht).le).le ht.le).trans
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul]

theorem node_cell {t x : ℝ} (ht : 0 < t) (j : ℕ)
    (hx : x ∈ Ioc ((j:ℝ)*t) (((j:ℝ)+1)*t)) :
    node t x = ((j:ℝ)+1)*t := by
  have he : ⌈x/t⌉₊ = j+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j),Nat.succ_sub_one,Nat.cast_succ]
    exact ⟨(lt_div_iff₀ ht).mpr hx.1,(div_le_iff₀ ht).mpr hx.2⟩
  rw [node,he,Nat.cast_add,Nat.cast_one]

theorem stair_int {t : ℝ} (ht : 0 < t) (N : ℕ) (f : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), stair f t N x) = sample f t N := by
  have hi (j : ℕ) :
      IntegrableOn (fun x => f (node t x)) (Ioc ((j:ℝ)*t) (((j:ℝ)+1)*t)) ∧
      (∫ x in Ioc ((j:ℝ)*t) (((j:ℝ)+1)*t), f (node t x)) = t*f (((j:ℝ)+1)*t) := by
    have he : (fun x => f (node t x)) =ᵐ[volume.restrict (Ioc ((j:ℝ)*t) (((j:ℝ)+1)*t))]
        (fun _ => f (((j:ℝ)+1)*t)) :=
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun _ hx => congrArg f (node_cell ht j hx))
    refine ⟨(integrableOn_const (by rw [volume_Ioc];exact ENNReal.ofReal_ne_top)).congr he.symm,?_⟩
    rw [integral_congr_ae he,setIntegral_const,volume_real_Ioc,smul_eq_mul,
      show ((j:ℝ)+1)*t-j*t=t by ring,max_eq_left ht.le]
  unfold stair
  rw [setIntegral_indicator measurableSet_Iic,inter_comm,Iic_inter_Ioi]
  suffices IntegrableOn (fun x => f (node t x)) (Ioc 0 (N*t)) ∧
      (∫ x in Ioc (0:ℝ) (N*t), f (node t x)) = sample f t N from this.2
  induction N with
  | zero => simp [sample]
  | succ n ih =>
    rw [Nat.cast_succ,← Ioc_union_Ioc_eq_Ioc (b:=(n:ℝ)*t) (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le)]
    refine ⟨integrableOn_union.mpr ⟨ih.1,(hi n).1⟩,?_⟩
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc ih.1 (hi n).1,ih.2,(hi n).2,sample,sample,Finset.sum_range_succ,mul_add]

theorem stair_meas {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ) (N : ℕ) :
    Measurable (stair f t N) := by
  apply Measurable.indicator _ measurableSet_Iic
  apply hf.comp
  have hc : Measurable (fun x : ℝ => ⌈x/t⌉₊) :=
    Nat.ceil_mono.measurable.comp (measurable_id.div_const t)
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc).mul_const t

end ModularTime.Gowdy.Early
