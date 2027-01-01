import ModularTime.AreaShiftStep

/-! Passage from uniform matrix errors to the physical threshold with
all speeds allowed at once. The matrix expansion is an explicit input. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

def price (D : ℝ → ℝ) (q B : ℝ) := value D (beta q B) / q
def leading (q B : ℝ) :=
  max 0 (π/(q+correction (min (q*B/π) 1))-B)

structure Spectral (D : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) : Prop where
  edge : ∀ᶠ n in atTop, Edge (D n) ∧ D n 1 = endChord n
  bound : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |D n x-linear n x| ≤ δ n
  rate : Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop (𝓝 0)

variable {q B e : ℝ} {D : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

theorem scale_leading (hq : 0 < q) (B : ℝ) :
    q*leading q B = target q (q*B) := by
  unfold leading target fraction
  rw [mul_max_of_nonneg _ _ hq.le,mul_zero,mul_sub,← mul_div_assoc]

theorem physical_bound {G : ℝ → ℝ} (h : Edge G) (h1 : G 1=endChord q) (hq : 16 ≤ q)
    (he : e ≤ 1/q) (hd : ∀ x ∈ Icc (0:ℝ) 1, |G x-linear q x| ≤ e) (hb : 0 ≤ B) :
    q^2*|price G q B-leading q B| ≤ q*e+76/q := by
  have hp : 0 < q := by linarith
  have ht := mul_le_mul_of_nonneg_left (price_step h h1 hq he hd hb) hp.le
  rw [← scale_leading hp] at ht
  have hc : value G (beta q B)-q*leading q B = q*(price G q B-leading q B) := by
    rw [price,mul_sub,mul_div_cancel₀ _ hp.ne']
  rw [hc,abs_mul,abs_of_pos hp,← mul_assoc,← sq] at ht
  exact ht.trans_eq (by field_simp)

theorem Spectral.uniform (a : Spectral D δ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      (n:ℝ)^2*|price (D n) n B-leading n B| ≤ e := by
  have hh := a.rate.add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 76)
  rw [add_zero] at hh
  filter_upwards [a.edge,a.bound,hh.eventually (gt_mem_nhds he),
    a.rate.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 16] with n ha hb hc hd hn
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  intro B hB
  apply le_trans _ (le_of_lt (show (n:ℝ)*δ n+76/n < e from hc))
  refine physical_bound ha.1 ha.2 hn' ?_ hb hB
  rw [le_div_iff₀ hp,mul_comm]
  exact le_of_lt hd

end ModularTime.Gowdy.HistoryReader.Shift
