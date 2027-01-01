import TorusSharpJointBasis
import TorusCappedPacketState

/-! # A finite neutral component invisible in norm but large in every shear -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet
open NormalField (Op)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {h d : ℝ} {x : ↥neutral}

open AntiWick.Infinite (AllOcc)

/-- No inhomogeneous oscillator is present in this basis vector. -/
def OnlyShear (μ : AllOcc) : Prop := ∀ a ∈ μ, ∃ i : Fin 5, a = mode i

private theorem all_counts (n : ℕ) : ∃ μ : Occ, OnlyShear μ.val ∧ ∀ i, num i μ = n := by
  have hu (i k : Fin 5) (μ : Occ) :
      num i (up k μ) = num i μ + if i = k then 1 else 0 := by
    split
    · subst k; exact num_up _ _
    · next hn => rw [num_up_ne hn,add_zero]
  have hs (i : Fin 5) {μ : Occ} (hp : OnlyShear μ.val) : OnlyShear (up i μ).val := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | h'
    · exact ⟨i,rfl⟩
    · exact hp a h'
  induction n with
  | zero => exact ⟨empty,by simp [OnlyShear,empty],num_empty⟩
  | succ n ih =>
    obtain ⟨μ,hp,hμ⟩ := ih
    refine ⟨up 0 (up 1 (up 2 (up 3 (up 4 μ)))), hs 0 (hs 1 (hs 2 (hs 3 (hs 4 hp)))),
      fun i => ?_⟩
    fin_cases i <;> simp +decide [hu,hμ]

/-- All five upward probes miss any prescribed finite initial support,
and the corresponding ladder coefficients exceed any prescribed scale. -/
theorem escape_probes (s : Finset Occ) (M : ℝ) :
    ∃ μ : Occ, OnlyShear μ.val ∧ ∀ i, up i μ ∉ s ∧ M < ‖amp (num i μ + 1)‖ := by
  let N := s.sup fun ν => ν.val.card
  obtain ⟨n,hn⟩ := exists_nat_gt (M^2 + (N:ℝ))
  obtain ⟨μ,hp,hμ⟩ := all_counts n
  refine ⟨μ,hp,fun i => ⟨?_,?_⟩⟩
  · intro hi
    have hN : num i (up i μ) ≤ N := (Multiset.count_le_card _ _).trans
      (Finset.le_sup (f := fun ν : Occ => ν.val.card) hi)
    rw [num_up,hμ] at hN
    have ht : N < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [hn,sq_nonneg M])
    omega
  · rw [hμ,amp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
    linarith only [hn,Nat.cast_nonneg (α:=ℝ) N]

private theorem up_ne_self (i : Fin 5) (μ : Occ) : up i μ ≠ μ := by
  intro he
  have hn := congrArg (num i) he
  rw [num_up] at hn
  omega

private theorem spike_Q (i : Fin 5) (μ : Occ) :
    ‖⟪j (e (up i μ)),j (Q i (e μ))⟫_ℂ‖ = ‖amp (num i μ + 1)‖ / 2 := by
  rw [Q,LinearMap.smul_apply,LinearMap.add_apply,lower_e,raise_e,map_smul,map_add,
    map_smul,map_smul,inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right,
    inner_e,if_neg (up_ne_down i μ),inner_e,if_pos rfl,mul_zero,zero_add,mul_one,
    norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  ring

private theorem spike_P (i : Fin 5) (μ : Occ) (hh : 0 < h) :
    ‖⟪j (e (up i μ)),j (P h i (e μ))⟫_ℂ‖ = h * ‖amp (num i μ + 1)‖ := by
  rw [P,LinearMap.smul_apply,LinearMap.sub_apply,lower_e,raise_e,map_smul,map_sub,
    map_smul,map_smul,inner_smul_right,inner_sub_right,inner_smul_right,inner_smul_right,
    inner_e,if_neg (up_ne_down i μ),inner_e,if_pos rfl,mul_zero,zero_sub,mul_one,
    norm_mul,norm_mul,norm_neg,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]

private theorem spike_residual (i : Fin 5) (μ : Occ) (A : Op D) (z : D)
    (hz : up i μ ∉ z.support) (ha : up i μ ∉ (A z).support)
    (hd : 0 < d) (b a : ℂ) :
    ‖b‖ * d * ‖⟪j (e (up i μ)),j (A (e μ))⟫_ℂ‖ ≤
      ‖b • j (A (z + (d:ℂ) • e μ)) - a • j (z + (d:ℂ) • e μ)‖ := by
  have he : ⟪j (e (up i μ)),j (z + (d:ℂ) • e μ)⟫_ℂ = 0 := by
    rw [map_add,map_smul,inner_add_right,inner_smul_right,inner_e,if_neg (up_ne_self i μ),
      inner_e_j,Finsupp.notMem_support_iff.mp hz,mul_zero,add_zero]
  let u := b • j (A (z + (d:ℂ) • e μ)) - a • j (z + (d:ℂ) • e μ)
  have hu := norm_inner_le_norm (𝕜 := ℂ) (j (e (up i μ))) u
  unfold u at hu
  rw [j_e_unit,one_mul,inner_sub_right,inner_smul_right,inner_smul_right,he,mul_zero,sub_zero,
    map_add,map_smul,map_add,map_smul,inner_add_right,inner_smul_right,inner_e_j,
    Finsupp.notMem_support_iff.mp ha,zero_add,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hd,← mul_assoc] at hu
  simpa only [map_add,map_smul] using hu

/-- One added pure-shear number state works for all ten observables at
once. The lower bounds survive any choice of scalar centers. -/
theorem shear_spike (z : D) (hh : 0 < h) (hd : 0 < d) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ μ : Occ, OnlyShear μ.val ∧ μ ∉ z.support ∧ ∀ (i : Fin 5) (a b : ℂ),
      let w := z + (d:ℂ) • e μ
      M < ‖(r:ℂ) • j (Q i w) - a • j w‖ ∧
      M < ‖(r:ℂ)⁻¹ • j (P h i w) - b • j w‖ := by
  let s := z.support ∪ Finset.univ.biUnion (fun i : Fin 5 =>
    (Q i z).support ∪ (P h i z).support)
  let c := min (r/2) (r⁻¹*h)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨μ,hμ,hm⟩ := escape_probes (s ∪ z.support.image (up 0)) (M/(c*d))
  have hn : μ ∉ z.support := fun h' =>
    (Finset.notMem_union.mp (hm 0).1).2 (Finset.mem_image_of_mem _ h')
  refine ⟨μ,hμ,hn,fun i a b => ?_⟩
  have ha := Finset.notMem_union.mp (Finset.notMem_union.mp (hm i).1).1
  have hi : up i μ ∉ (Q i z).support ∪ (P h i z).support :=
    fun h' => ha.2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h'⟩)
  have hl := (div_lt_iff₀ (mul_pos hc hd)).mp (hm i).2
  have hq := spike_residual i μ (Q i) z ha.1 (Finset.notMem_union.mp hi).1 hd (r:ℂ) a
  have hp := spike_residual i μ (P h i) z ha.1 (Finset.notMem_union.mp hi).2 hd (r:ℂ)⁻¹ b
  rw [spike_Q,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hq
  rw [spike_P i μ hh,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hp
  dsimp only
  constructor
  · refine lt_of_lt_of_le (hl.trans_le ?_) hq
    have hi' : c ≤ r/2 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi' hd.le)
      (norm_nonneg _)).trans_eq (by ring)
  · refine lt_of_lt_of_le (hl.trans_le ?_) hp
    have hi' : c ≤ r⁻¹*h := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi' hd.le)
      (norm_nonneg _)).trans_eq (by ring)

#print axioms escape_probes
#print axioms shear_spike

end ADM.Quantum.Sharp.Free
