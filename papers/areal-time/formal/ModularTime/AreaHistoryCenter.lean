import ModularTime.AreaHistory
import ModularTime.AreaMatrixRoot

/-! Conditional reference covariances pulled back by one evolution.
Minimizing a mean excitation leaves a fixed offset and a single
new reference, with a renormalized weight on each mode. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Finset Real Cov
set_option maxHeartbeats 950000
variable {T : Type*} [Fintype T] {p : T → ℝ} {A : T → Cov}

def mix (p : T → ℝ) (A : T → Cov) : Cov :=
  ⟨∑ a, p a*(A a).P, ∑ a, p a*(A a).Q, ∑ a, p a*(A a).R⟩

def spread (p : T → ℝ) (A : T → Cov) :=
  ∑ a, p a * ∑ b, p b * (A a).loss (A b)

def mass (p : T → ℝ) (A : T → Cov) := √(mix p A).det

def center (p : T → ℝ) (A : T → Cov) : Cov :=
  let M := mix p A
  ⟨M.P/mass p A,M.Q/mass p A,M.R/mass p A⟩

def base (p : T → ℝ) (A : T → Cov) := 2*(mass p A-1)

theorem mix_form (p : T → ℝ) (A : T → Cov) (V : Cov) :
    (mix p A).form V = ∑ a, p a*(A a).form V := by
  simp only [form,mix,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem mix_loss (hs : ∑ a, p a = 1) (A : T → Cov) (V : Cov) :
    (mix p A).loss V = ∑ a, p a*(A a).loss V := by
  simp only [loss,mix_form,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]

theorem spread_eq (hs : ∑ a, p a = 1) (A : T → Cov) :
    spread p A = 2*((mix p A).det-1) := by
  have he (a : T) : (A a).loss (mix p A) = ∑ b, p b*(A a).loss (A b) := by
    rw [loss,Cov.symm,← loss,mix_loss hs]
    exact sum_congr rfl (fun b _ => by rw [loss,loss,Cov.symm])
  unfold spread
  simp_rw [← he]
  rw [← mix_loss hs]
  unfold loss form Cov.det
  ring

theorem spread_nonneg (hp : ∀ a, 0 ≤ p a) (hA : ∀ a, (A a).ground) :
    0 ≤ spread p A :=
  sum_nonneg (fun i _ => mul_nonneg (hp i) (sum_nonneg (fun j _ =>
    mul_nonneg (hp j) (Cov.nonneg (hA i) (hA j).phys))))

theorem mix_phys (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) : (mix p A).phys := by
  have hd : 1 ≤ (mix p A).det := by linarith only [spread_eq hs A,spread_nonneg hp hA]
  have hh : 0 ≤ (mix p A).P := sum_nonneg (fun i _ => mul_nonneg (hp i) (hA i).1.le)
  refine ⟨lt_of_le_of_ne hh ?_,hd⟩
  intro h
  unfold Cov.det at hd
  rw [← h] at hd
  nlinarith [sq_nonneg (mix p A).R]

theorem mass_ge (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) : 1 ≤ mass p A := by
  simpa only [mass,Real.sqrt_one] using Real.sqrt_le_sqrt (mix_phys hp hs hA).2

theorem center_ground (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) : (center p A).ground := by
  have hm : 0 < mass p A := one_pos.trans_le (mass_ge hp hs hA)
  have hd : 0 < (mix p A).det := one_pos.trans_le (mix_phys hp hs hA).2
  refine ⟨div_pos (mix_phys hp hs hA).1 hm,?_⟩
  simp only [Cov.det,center,div_mul_div_comm,div_pow,← pow_two,← sub_div]
  change (mix p A).det/(mass p A)^2 = 1
  rw [mass,Real.sq_sqrt hd.le,div_self hd.ne']

theorem base_eq (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) :
    base p A = spread p A / (mass p A + 1) := by
  have hm := mass_ge hp hs hA
  have h : mass p A ^ 2 = (mix p A).det :=
    Real.sq_sqrt (zero_le_one.trans (mix_phys hp hs hA).2)
  rw [base,eq_div_iff (by linarith : mass p A + 1 ≠ 0)]
  linarith only [spread_eq hs A,h]

theorem decompose (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) (V : Cov) :
    ∑ a, p a*(A a).loss V = base p A + mass p A*(center p A).loss V := by
  have hm : 0 < mass p A := one_pos.trans_le (mass_ge hp hs hA)
  rw [← mix_loss hs]
  simp only [loss,form,center,base]
  field_simp
  ring

theorem minimum (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) :
    (∀ V : Cov, V.phys → base p A ≤ ∑ a, p a*(A a).loss V) ∧
    (∑ a, p a*(A a).loss (center p A)) = base p A := by
  constructor
  · intro V hv
    rw [decompose hp hs hA]
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (mass_ge hp hs hA))
      (Cov.nonneg (center_ground hp hs hA) hv))
  rw [decompose hp hs hA,loss,Cov.self (center_ground hp hs hA)]
  ring

theorem transport (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) (M : T → Transfer) (V : Cov) :
    ∑ a, p a*((M a).act (A a)).loss ((M a).act V) =
      base p A + mass p A*(center p A).loss V := by
  simp_rw [Transfer.loss]
  exact decompose hp hs hA V

end ModularTime.Gowdy.History
