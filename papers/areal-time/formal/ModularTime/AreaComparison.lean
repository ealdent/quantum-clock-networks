import ModularTime.AreaGroup

/-! Full and paired design roots differ by a constant uniform in all
resource parameters. Index the N harmonics and the odd pairs from zero. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset
set_option maxHeartbeats 1100000
variable {N : ℕ} {p s η m T x y E : ℝ}

abbrev Pairs (N : ℕ) := Fin ((N+2)/4)
def pack (hN : 2 ≤ N) (i : Fin N) : Pairs N := ⟨(i.val-1)/4,by omega⟩
def index (i : Fin N) : ℝ := i.val+1
def base (i : Pairs N) : ℝ := 2*(i.val:ℝ)+1

theorem base_pos (i : Pairs N) : 0 < base i := by unfold base;positivity
theorem index_pos (i : Fin N) : 0 < index i := by unfold index;positivity

theorem bases (i : Pairs N) : 2*base i ≤ N := by
  have : 2*(2*i.val+1) ≤ N := by unfold Pairs at i;omega
  unfold base;exact_mod_cast this

theorem pack_range (hN : 2 ≤ N) (i : Fin N) :
    base (pack hN i) ≤ index i ∧ index i ≤ 5*base (pack hN i) := by
  have h : 2*((i.val-1)/4)+1 ≤ i.val+1 ∧ i.val+1 ≤ 5*(2*((i.val-1)/4)+1) := by omega
  unfold base index pack
  dsimp only
  exact_mod_cast h

theorem pack_small (hN : 2 ≤ N) : small (pack hN) := by
  intro j
  conv_rhs => rw [← card_range 5]
  apply card_le_card_of_injOn (fun i : Fin N => i.val%5)
  · intro i _;exact mem_range.mpr (Nat.mod_lt i.val (by decide : 0 < 5))
  · intro i hi l hl he
    have a : (i.val-1)/4 = j.val := congrArg Fin.val (mem_filter.mp hi).2
    have b : (l.val-1)/4 = j.val := congrArg Fin.val (mem_filter.mp hl).2
    dsimp only at he
    exact Fin.ext (by omega)

def multiplier (p s : ℝ) := (5:ℝ)^(max s ((1+max 1 p)/2))

theorem mult_pos (p s : ℝ) : 0 < multiplier p s := by unfold multiplier;positivity

theorem mult_sq (p s : ℝ) : 5*(5:ℝ)^(max 1 p) ≤ (multiplier p s)^2 := by
  unfold multiplier
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5)]
  calc
    _ = (5:ℝ)^(1+max 1 p) := by rw [Real.rpow_add (by norm_num),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by push_cast;linarith [le_max_right s ((1+max 1 p)/2)])

theorem factor {k j a q C : ℝ} (hk : 0 < k) (hj : 0 < j) (hj' : j ≤ 5*k)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hc : (5:ℝ)^q ≤ C) : a/k^q ≤ C*(a/j^q) := by
  have hu := Real.rpow_le_rpow hj.le hj' hq
  rw [Real.mul_rpow (by norm_num) hk.le] at hu
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) ha).trans_eq (by ring)

def designAt {ι : Type*} [Fintype ι] (j : ι → ℝ) (p s E η m T x : ℝ) :=
  root m T (fun i => 1/(j i)^2) (fun i => η/(j i)^s) (fun i => E/(j i)^p) x

theorem compare (hN : 2 ≤ N) (hm : 0 ≤ m) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hx : designAt (index (N:=N)) p s E η m (2*T) x)
    (hy : designAt (base (N:=N)) p s E η m T y) :
    y ≤ multiplier p s * x := by
  obtain ⟨hx0,n,hn,_,hv⟩ := hx
  let H := (5:ℝ)^(max 1 p)
  have hH : 5 ≤ H := by
    simpa [H] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 5) (le_max_left (1:ℝ) p)
  have hd (i : Fin N) : 0 ≤ E/(index i)^p := by have := index_pos i;positivity
  have hD (i : Pairs N) : 0 ≤ E/(base i)^p := by have := base_pos i;positivity
  have ha (i : Pairs N) : 0 ≤ η/(base i)^s := by have := base_pos i;positivity
  have hu := mult_pos p s
  apply root.bound hy ha hD (mul_pos hu hx0).le
    (group_caps (pack_small hN) hm hT hn).1
  refine hv.ge.trans (group_value (pack_small hN) hm hT hn hd hD
    (fun _ => le_max_right _ _) hH hu.le (mult_sq p s) ?_ ?_)
  · intro i
    exact factor (base_pos _) (index_pos _) (pack_range hN i).2 hE hp
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _))
  · intro i
    have h₁ := factor (base_pos _) (index_pos _) (pack_range hN i).2 hη hs
      (show (5:ℝ)^s ≤ multiplier p s from
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))
    have h₂ := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (base_pos _))
      (pow_le_pow_left₀ (base_pos _).le (pack_range hN i).1 2)
    unfold excess
    rw [mul_max_of_nonneg _ _ hu.le,mul_zero,mul_sub,← mul_assoc]
    exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (mul_pos hu hx0).le)
      h₁) le_rfl

end ModularTime.Gowdy.Design
