import ModularTime.AreaWKB

/-! Every fixed finite iteration starting with the massless frequency.
On low modes an arbitrary positive completion is allowed. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 850000

def iter : ℕ → Fn
  | 0 => fun _ => 1
  | n+1 => step (iter n)

def order (n : ℕ) := 2 + 2*n
def coeff : ℕ → ℝ
  | 0 => -1/8
  | n+1 => -((order n:ℝ)+1)*(order n)*coeff n/4

variable {f g : Fn} {d : ℕ} {C t : ℝ}

theorem order_pos (n : ℕ) : 0 < order n := by unfold order; omega

theorem coeff_nonzero (n : ℕ) : coeff n ≠ 0 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [coeff]
    have h : 0 < (order n : ℝ) := by exact_mod_cast order_pos n
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (by positivity)) h.ne') ih) (by norm_num)

theorem iter_good (n : ℕ) : Good (iter n) := by
  induction n with
  | zero => exact ⟨contDiffAt_const,rfl⟩
  | succ n ih => exact ih.next

theorem first (u : ℝ) : iter 1 u = √(1+u^2/4) := by
  have hJ : J (iter 0) = fun _ => 0 := by ext; simp [J,Euler,iter]
  rw [iter,step,rad,K,hJ]
  simp [Euler]

theorem seed_to (hf : Good f) (hg : Good g)
    (law : ∀ᶠ u in 𝓝 (0:ℝ), (g u)^2 = rad f u) : Leading (iter 0) g 2 (-1/8) := by
  let a (u : ℝ) := -(1/4+K f u)/(1+g u)
  have ha : Smooth a := ((contDiffAt_const.add hf.smooth_K).neg).div
    (contDiffAt_const.add hg.smooth) (by rw [hg.unit]; norm_num)
  refine ⟨a,ha,by norm_num [a,K,J,Euler,hg.unit],?_⟩
  filter_upwards [hg.pos,law] with u hp he
  unfold a
  rw [iter,← mul_div_assoc,eq_div_iff (by positivity)]
  unfold rad at he
  linarith

theorem seed (hg : Exact g) : Leading (iter 0) g 2 (-1/8) :=
  seed_to hg.toGood hg.toGood hg.law

/-- Successive iterates carry the same nonzero coefficient even without
a smooth fixed point. -/
theorem adjacent (n : ℕ) :
    Leading (iter n) (iter (n+1)) (order n) (coeff n) := by
  induction n with
  | zero => exact seed_to (iter_good 0) (iter_good 1) (iter_good 0).step_sq
  | succ n ih =>
    rw [coeff,show order (n+1) = order n+2 by unfold order;omega]
    exact advance_to (iter_good n) (iter_good (n+1)) (iter_good (n+2))
      (iter_good (n+1)).step_sq (order_pos n) ih

theorem leading (hg : Exact g) (n : ℕ) :
    Leading (iter n) g (order n) (coeff n) := by
  induction n with
  | zero => exact seed hg
  | succ n ih =>
    rw [iter,coeff,show order (n+1) = order n+2 by unfold order;omega]
    exact advance (iter_good n) hg (order_pos n) ih

/-- Low-frequency completion is immaterial to a weighted-domain boundary. -/
def family (f : Fn) (t : ℝ) (i : ℕ) :=
  let u := tick i / t
  if 0 < f u then Cov.ref (f u) (shear f u) else Cov.ref 1 0

theorem family_ground (f : Fn) (t : ℝ) (i : ℕ) : (family f t i).ground := by
  unfold family
  dsimp only
  split
  · exact Cov.ref_ground (by assumption) _
  · exact Cov.ref_ground one_pos _

theorem profile (hf : Good f) (hg : Good g) (ht : 0 < t) (hd : 0 < d)
    (he : Leading f g d C) :
    Cov.asymp (family g t) (family f t) (2*d) (C^2/t^(2*d)) := by
  obtain ⟨b,hb,_,hJ⟩ := leading_J hf hg hd he
  obtain ⟨a,ha,ha0,hA⟩ := he
  let l (u : ℝ) := (a u^2+(u*b u/2)^2)/(g u*f u)/t^(2*d)
  have hl : ContinuousAt l 0 := by
    have h1 := ha.continuousAt
    have h2 := hb.continuousAt
    have h3 := hg.smooth.continuousAt
    have h4 := hf.smooth.continuousAt
    unfold l
    exact ((h1.pow 2 |>.add (((continuousAt_id.mul h2).div_const _).pow 2)).div
      (h3.mul h4) (by rw [hg.unit,hf.unit]; norm_num)).div_const _
  have htend : Tendsto (fun i => tick i/t) atTop (𝓝 0) := by
    simpa using small_tick.div_const t
  have hlim : Tendsto (fun i => l (tick i/t)) atTop (𝓝 (C^2/t^(2*d))) := by
    have eq : l 0 = C^2/t^(2*d) := by simp [l,ha0,hg.unit,hf.unit]
    rw [← eq]
    exact hl.tendsto.comp htend
  refine hlim.congr' ?_
  filter_upwards [htend.eventually hf.pos, htend.eventually hg.pos,
    htend.eventually hA,htend.eventually hJ] with i hp hq h1 h2
  let u := tick i/t
  have hS : shear g u - shear f u = -(u^d*(u*b u/2)) := by
    change J f u-J g u = u^d*b u at h2
    unfold shear; linear_combination -(u/2)*h2
  change l u = (family g t i).loss (family f t i)/(tick i)^(2*d)
  simp only [family,if_pos hp,if_pos hq]
  rw [Cov.ref_gap hq hp,hS,← neg_sub (f u),h1,neg_sq,neg_sq,mul_pow,mul_pow,
    ← mul_add,← pow_mul, Nat.mul_comm d 2]
  have hi := tick_pos i
  unfold u l
  simp only [div_pow]
  field_simp

theorem iter_profile (hg : Exact g) (ht : 0 < t) (n : ℕ) :
    Cov.asymp (family g t) (family (iter n) t) (2*order n)
      ((coeff n)^2/t^(2*order n)) :=
  profile (iter_good n) hg.toGood ht (order_pos n) (leading hg n)

end ModularTime.Gowdy.WKB
