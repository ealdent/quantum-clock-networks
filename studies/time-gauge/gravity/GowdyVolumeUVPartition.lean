import GowdyVolumeProp

/-! # A partition obstruction for an arbitrary scalar correction

Two finite partitions suffice. The first tests the corrected displacement
on adjacent mesh points. The second tests the gain of the monotone profile
on a fixed interval. The correction and the driving function enter the
size threshold only through their endpoint differences. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVPartition
open Filter Set
open scoped Topology
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem unit_gain (f : ℝ → ℝ) {m : ℕ} (hm : 0 < m) {d : ℝ}
    (h : (m:ℝ)*d < f 1 - f 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ b-a = 1/(m:ℝ) ∧ d < f b - f a := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let g (j : ℕ) := f (j/(m:ℝ))
  have hg : ∃ j ∈ Finset.range m, d < g (j+1) - g j := by
    by_contra! hn
    have hs : ∑ j ∈ Finset.range m, (g (j+1) - g j) ≤ ∑ _j ∈ Finset.range m, d :=
      Finset.sum_le_sum hn
    rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
    exact h.not_ge (by simpa only [g,Nat.cast_zero,zero_div,div_self hp.ne'] using hs)
  obtain ⟨j,hj,hd⟩ := hg
  refine ⟨j/(m:ℝ),((j+1:ℕ):ℝ)/m,by positivity,?_,?_,?_,hd⟩
  · exact div_lt_div_of_pos_right (by push_cast; linarith) hp
  · exact (div_le_one hp).mpr (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  · push_cast
    ring

variable {M F : ℝ → ℝ} {H : ℕ → ℝ} {C : ℝ}

/-- For a step of at least L B / m, the detector beats the required
C / m gain at a threshold inside the original test interval. -/
theorem profile_gain (hM : Monotone M) {u B L s : ℝ} (hB : 0 < B)
    (hΔ : M u < M (u+B)) (hL : 0 < L) (hC : 2*C < L * (M (u+B) - M u))
    {m : ℕ} (hm : L ≤ (m:ℝ)) (hs : L*B/(m:ℝ) ≤ s) :
    ∃ c ∈ Icc u (u+B), M c + C/(m:ℝ) < M (c+s) := by
  have hp := hL.trans_le hm
  let n := ⌊(m:ℝ)/L⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hq : (0:ℝ) < n := by exact_mod_cast hn
  have hlow : (m:ℝ) < (n:ℝ)*L := by
    apply (div_lt_iff₀ hL).mp
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((m:ℝ)/L)
  have hhigh : (n:ℝ)*L ≤ 2*m := by
    have h := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hp.le hL.le))
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith only [hm,h]
  have hd : (n:ℝ)*(C/m) < M (u+B) - M u := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hp).mpr
    linarith only [mul_lt_mul_of_pos_left hC hq,
      mul_le_mul_of_nonneg_right hhigh (sub_nonneg.mpr hΔ.le)]
  obtain ⟨a,b,ha,hab,hb,he,hg⟩ := unit_gain (fun x => M (u+x*B)) hn
    (d := C/m) (by simpa only [one_mul,zero_mul,add_zero] using hd)
  refine ⟨u+a*B,⟨le_add_of_nonneg_right (mul_nonneg ha hB.le),?_⟩,?_⟩
  · exact add_le_add le_rfl (mul_le_of_le_one_left hB.le (hab.le.trans hb))
  apply lt_of_lt_of_le (lt_sub_iff_add_lt'.mp hg)
  apply hM
  have hstep : (b-a)*B ≤ s := by
    rw [he,one_div,inv_mul_eq_div]
    exact le_trans ((div_le_div_iff₀ hq hp).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hlow.le hB.le])) hs
  linarith only [hstep]

/-- Finite version with explicit threshold and fixed compact detector range. -/
theorem at_mesh (hM : Monotone M) {u B L : ℝ} (hB : 0 < B)
    (hΔ : M u < M (u+B)) (hL : 0 < L) (hC : 2*C < L * (M (u+B) - M u))
    (r : ℝ → ℝ) {m : ℕ} (hm : L ≤ (m:ℝ))
    (h : L*B < (F 1 - F 0)*H m - (r 1 - r 0)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ b-a = 1/(m:ℝ) ∧ c ∈ Icc u (u+B) ∧
      M c + C/m < M (c - ((r b - r a) - (F b - F a)*H m)) := by
  have hp := hL.trans_le hm
  have hn : 0 < m := by exact_mod_cast hp
  obtain ⟨a,b,ha,hab,hb,he,hd⟩ := unit_gain (fun x => F x * H m - r x) hn
    (d := L*B/m) (by rw [mul_div_cancel₀ _ hp.ne']; linarith only [h])
  obtain ⟨c,hc,hg⟩ := profile_gain hM hB hΔ hL hC hm hd.le
  refine ⟨a,b,c,ha,hab,hb,he,hc,?_⟩
  convert hg using 2
  ring

theorem obstruction_eventually (hM : Monotone M)
    (hΔ : ∃ c B : ℝ, 0 < B ∧ M c < M (c+B)) (hH : Tendsto H atTop atTop)
    (hF : F 0 < F 1) (hC : 0 ≤ C) (r : ℝ → ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ a b c : ℝ, 0 < m ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      |b-a| ≤ 1/(m:ℝ) ∧ M c + C/m < M (c - ((r b - r a) - (F b - F a)*H m)) := by
  obtain ⟨u,B,hB,hg⟩ := hΔ
  have hd := sub_pos.mpr hg
  let L := (2*C+1)/(M (u+B) - M u)
  have hL : 0 < L := div_pos (by positivity) hd
  have hbound : 2*C < L * (M (u+B) - M u) := by
    unfold L
    rw [div_mul_cancel₀ _ hd.ne']
    linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop L,
    hH.eventually_gt_atTop ((L*B + (r 1 - r 0))/(F 1 - F 0))] with m hm hh
  have h := (div_lt_iff₀ (sub_pos.mpr hF)).mp hh
  obtain ⟨a,b,c,ha,hab,hb,he,_,hc⟩ := at_mesh (F := F) (H := H) hM hB hg hL hbound r hm
    (by linarith only [h])
  refine ⟨a,b,c,by exact_mod_cast hL.trans_le hm,ha,hab,hb,?_,hc⟩
  rw [abs_of_pos (sub_pos.mpr hab),he]

theorem obstruction_large (hM : Monotone M)
    (hΔ : ∃ c B : ℝ, 0 < B ∧ M c < M (c+B)) (hH : Tendsto H atTop atTop)
    (hF : F 0 < F 1) (hC : 0 ≤ C) (r : ℝ → ℝ) (n : ℕ) :
    ∃ (m : ℕ) (a b c : ℝ), n ≤ m ∧ 0 < m ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      |b-a| ≤ 1/(m:ℝ) ∧ M c + C/m < M (c - ((r b - r a) - (F b - F a)*H m)) := by
  obtain ⟨m,hn,a,b,c,h⟩ := ((eventually_ge_atTop n).and
    (obstruction_eventually hM hΔ hH hF hC r)).exists
  exact ⟨m,a,b,c,hn,h⟩

theorem obstruction (hM : Monotone M)
    (hΔ : ∃ c B : ℝ, 0 < B ∧ M c < M (c+B)) (hH : Tendsto H atTop atTop)
    (hF : F 0 < F 1) (hC : 0 ≤ C) (r : ℝ → ℝ) :
    ∃ (m : ℕ) (a b c : ℝ), 0 < m ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      |b-a| ≤ 1/(m:ℝ) ∧ M c + C/m < M (c - ((r b - r a) - (F b - F a)*H m)) :=
  (obstruction_eventually hM hΔ hH hF hC r).exists

#print axioms profile_gain
#print axioms at_mesh
#print axioms obstruction_eventually
#print axioms obstruction_large
#print axioms obstruction

end ADM.Gowdy.VolumeUVPartition
