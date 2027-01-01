import GowdyVolumeGraphMeshEdge

/-! # A lower bound uniform in field-mesh refinement
With 8a ≤ mδ and δ ≤ a, the positive part C costs at least a fixed
multiple of N² on every normalized state. The coefficient only uses
a and lower bounds for the Planck parameter and log area.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

def meshGap (a u s : ℝ) := min ((u/(4*a))^2) ((Real.exp s * a)^2 / 3)

theorem meshGap_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℝ) :
    0 < meshGap a u s := by
  unfold meshGap
  positivity

theorem meshGap_le {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hl : a ≤ δ) (hr : δ ≤ 2 * a) (hh : u ≤ |hbar|) (hb : s ≤ b) :
    meshGap a u s ≤ gap δ hbar b := by
  have hd := ha.trans_le hl
  unfold meshGap gap
  apply min_le_min
  · have hv : u/(4*a) ≤ |hbar/(2*δ)| := by
      rw [abs_div,abs_of_pos (show 0 < 2*δ by positivity)]
      exact div_le_div₀ (abs_nonneg _) hh (by positivity) (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hv 2).trans_eq (sq_abs _)
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (Real.exp_le_exp.mpr hb) hl ha.le (Real.exp_pos _).le) 2) (by norm_num)

omit [NeZero m] in
theorem choose_steps {a : ℝ} (ha : 0 < a) (hd : 0 < δ) (hsmall : δ ≤ a)
    (hspan : 8*a ≤ (m:ℝ)*δ) :
    ∃ r : ℕ, 0 < r ∧ 4*r ≤ m ∧ a ≤ (r:ℝ)*δ ∧ (r:ℝ)*δ ≤ 2*a := by
  let r := ⌈a/δ⌉₊
  have hl : a ≤ (r:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hr : (r:ℝ)*δ ≤ 2*a := by
    have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := a/δ) (by positivity)).le hd.le
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at he
    exact he.trans (by linarith)
  refine ⟨r,?_,?_,hl,hr⟩
  · by_contra! h
    have eq : r = 0 := by omega
    rw [eq,Nat.cast_zero,zero_mul] at hl
    exact ha.not_ge hl
  · have hw : (4:ℝ)*r ≤ (m:ℝ) :=
      (mul_le_mul_iff_left₀ hd).mp (by linarith only [hspan,hr])
    exact_mod_cast hw

theorem mesh_lower {a u s : ℝ} (ha : 0 < a) (hu : 0 < u) (hh : u ≤ |hbar|) (hb : s ≤ b)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : Space N m) :
    (N:ℝ)^2 * meshGap a u s * ‖x‖^2 ≤ (⟪x,C A b x⟫_ℂ).re := by
  obtain ⟨r,hr,hm,hl,hv⟩ := choose_steps δ ha hd hsmall hspan
  have hs := meshGap_le ((r:ℝ)*δ) hbar b ha hu hl hv hh hb
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    (sq_nonneg _)).trans (hop_lower δ η hbar b hr hN hm x)

theorem physical_mesh_lower {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hh : u ≤ |hbar|) (hb : s ≤ b)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : fixed A) :
    (N:ℝ)^2 * meshGap a u s * ‖x‖^2 ≤ (⟪x,(physical A).C b x⟫_ℂ).re := by
  change (N:ℝ)^2 * meshGap a u s * ‖(x : Space N m)‖^2 ≤
    (⟪(x : Space N m),((physical A).C b x : Space N m)⟫_ℂ).re
  rw [physical_C]
  exact mesh_lower δ η hbar b ha hu hh hb hN hd hsmall hspan x.val

#print axioms meshGap
#print axioms meshGap_pos
#print axioms meshGap_le
#print axioms choose_steps
#print axioms mesh_lower
#print axioms physical_mesh_lower

end ADM.Gowdy.VolumeGraph
