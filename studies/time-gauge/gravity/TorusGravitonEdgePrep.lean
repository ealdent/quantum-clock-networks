import TorusGravitonEdgePrepSupport

/-! # One physical input for any finite list of pair phases -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode neutral vacuum vacuum_unit)
open AntiWick.Infinite.Occupation (ModeBound)
open TorusAtlas.Clip.Boundary (particles)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {S : Finset Site} {i : Site} {x : ↥neutral} {z : Site → ℂ} {N L : ℕ}

/-- The same neutral vector supplies every requested local phase table. -/
structure Prepared (S : Finset Site) (z : Site → ℂ) (N : ℕ) (x : ↥neutral) : Prop where
  unit : ‖x‖ = 1
  finite : x ∈ particles
  support : ∀ μ, x.val μ ≠ 0 → PairBox S N μ
  phase : ∀ i ∈ S, ‖z i‖ = 1
  table : ∀ i ∈ S, ∀ n m : ℕ, unitEntry i x.val n m =
    if n ≤ N ∧ m ≤ N then conj (z i)^n * (z i)^m / ((N:ℂ)+1) else 0

theorem Prepared.bound (h : Prepared S z N x) (j : AllMode) : ModeBound x.val j (N:ℝ) :=
  modeBound_of_support h.unit h.support j

theorem prepared_vacuum (z : Site → ℂ) (N : ℕ) : Prepared ∅ z N vacuum := by
  have hv (μ) (hμ : μ ≠ 0) : vacuum.val μ = 0 := by
    change basis AllMode 0 μ = 0
    rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hμ]
  refine ⟨vacuum_unit,⟨{0},fun μ hμ => hv μ (by simpa using hμ)⟩,?_,by simp,by simp⟩
  intro μ hμ
  have he : μ = 0 := by_contra fun h => hμ (hv μ h)
  subst μ
  exact ⟨by simp,by simp,by simp⟩

theorem Prepared.insert (h : Prepared S z N x) (hi : i ∉ S) (hz : ‖z i‖ = 1) :
    Prepared (insert i S) z N (prepareAt i (z i) N x) := by
  have he := empty_of_support h.support hi
  refine ⟨prepareAt_unit he h.unit hz N,prepareAt_finite h.finite _ _ _,?_,?_,?_⟩
  · intro μ hμ
    obtain ⟨n,hn,r,hr,rfl⟩ := prepareAt_support hμ
    exact (h.support r hr).insert hi hn
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz
    exact h.phase j hj
  · intro j hj n m
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact prepareAt_table he h.unit _ _ _ _
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [prepareAt_other hij he hz,h.table j hj]

/-- Start from vacuum, inserting the normalized phase column at each fresh site. -/
theorem exists_prepared (S : Finset Site) (z : Site → ℂ) (N : ℕ)
    (hz : ∀ i ∈ S, ‖z i‖ = 1) : ∃ x : ↥neutral, Prepared S z N x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨vacuum,prepared_vacuum z N⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    exact ⟨_,hx.insert hi (hz i (Finset.mem_insert_self _ _))⟩

/-- Rotating the d-th diagonal removes its phase. The surviving terms stop at N-d. -/
theorem Prepared.rotated (h : Prepared S z N x) (hi : i ∈ S) (hL : N < L) (d : ℕ) :
    (conj (z i)^d * moment L d (unitEntry i x.val)).re =
      ∑ j ∈ Finset.range (N+1-d), taper L j / ((N:ℝ)+1) := by
  have ht (j : ℕ) : (conj (z i)^d * ((taper L j:ℂ) * unitEntry i x.val j (j+d))).re =
      if j < N+1-d then taper L j / ((N:ℝ)+1) else 0 := by
    rw [h.table i hi]
    by_cases hj : j < N+1-d
    · have hc : conj (z i)^d * (conj (z i)^j * (z i)^(j+d)) = 1 := by
        rw [← mul_assoc,mul_comm _ (conj (z i)^j),← pow_add,unit_phase_product (h.phase i hi)]
      rw [if_pos (show j ≤ N ∧ j+d ≤ N by omega),if_pos hj,mul_left_comm,
        ← mul_div_assoc,hc,← mul_div_assoc,mul_one,← Complex.ofReal_natCast,
        ← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]
    rw [if_neg (show ¬ (j ≤ N ∧ j+d ≤ N) by omega),if_neg hj,mul_zero,mul_zero,Complex.zero_re]
  have he : (Finset.range L).filter (fun j => j < N+1-d) = Finset.range (N+1-d) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [moment,Finset.mul_sum,Complex.re_sum,Finset.sum_congr rfl (fun j _ => ht j),
    ← Finset.sum_filter,he]

private theorem taper_total {M : ℕ} (hL : 0 < L) (hM : M ≤ L) :
    ∑ j ∈ Finset.range M, taper L j =
      (M:ℝ) - (M:ℝ) * ((M:ℝ)-1) / (2*(L:ℝ)) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega),taper,Nat.cast_sub (by omega),Nat.cast_succ]
    have h : (L:ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The adjacent diagonal loses exactly the last term of the diagonal average. -/
theorem Prepared.loss_eq (h : Prepared S z N x) (hi : i ∈ S) (hL : N < L) :
    1 - (moment L 0 (unitEntry i x.val)).re = (N:ℝ) / (2*L) ∧
    1 - (conj (z i) * moment L 1 (unitEntry i x.val)).re =
      (N:ℝ) / (2*L) + taper L N / ((N:ℝ)+1) := by
  have h₀ := h.rotated hi hL 0
  have h₁ := h.rotated hi hL 1
  rw [pow_zero,one_mul,Nat.sub_zero] at h₀
  rw [pow_one,Nat.add_sub_cancel] at h₁
  have hd : 1 - (moment L 0 (unitEntry i x.val)).re = (N:ℝ) / (2*L) := by
    have hp : 0 < L := by omega
    rw [h₀,← Finset.sum_div,taper_total hp hL,Nat.cast_succ]
    field_simp
    ring
  rw [Finset.sum_range_succ,← h₁] at h₀
  exact ⟨hd,by linarith only [hd,h₀]⟩

theorem Prepared.moments (h : Prepared S z N x) (hi : i ∈ S) (hL : N < L) :
    1 - (moment L 0 (unitEntry i x.val)).re ≤ (N:ℝ) / L ∧
    1 - (conj (z i) * moment L 1 (unitEntry i x.val)).re ≤
      (N:ℝ) / L + 1 / ((N:ℝ)+1) := by
  obtain ⟨h₀,h₁⟩ := h.loss_eq hi hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd : (N:ℝ) / (2*L) ≤ (N:ℝ) / L :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (by linarith)
  have ht : taper L N ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le _ _)) hp.le
  rw [h₀,h₁]
  exact ⟨hd,add_le_add hd (div_le_div_of_nonneg_right ht (by positivity))⟩

#print axioms Prepared.bound
#print axioms prepared_vacuum
#print axioms Prepared.insert
#print axioms exists_prepared
#print axioms Prepared.rotated
#print axioms Prepared.loss_eq
#print axioms Prepared.moments

end ADM.Quantum.Osgood.Pair.Edge
