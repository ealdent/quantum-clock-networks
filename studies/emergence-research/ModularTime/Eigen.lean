import ModularTime.Diagonal

/-! Apply the dual bound to the two classical distributions obtained
when the input is in one eigenspace of the first sign. -/
namespace ModularTime.Swap.Diagonal
open Real Finset
noncomputable section
variable {V W Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Y]

def diff (A B : V →ₗ[ℝ] V) (x : V) (m : V →ₗ[ℝ] W) (k : Outcome) :=
  ‖m (test B k.2 (test A k.1 x))‖^2 - ‖m (test A k.1 (test B k.2 x))‖^2

def tv (A B : V →ₗ[ℝ] V) (x : V) (M : Y → V →ₗ[ℝ] W) :=
  (∑ y, ∑ k, |diff A B x (M y) k|)/2

theorem split (A B : V →ₗ[ℝ] V) (x : V) (e : A x = x) (m : V →ₗ[ℝ] W)
    (t : Bool) :
    let c := m (minus A B x)
    let w := m (plus A B x)
    let u := m x
    diff A B x m (false,t) = -‖c‖^2/4 ∧
    diff A B x m (true,t) =
      (‖c‖^2 + 2*inner ℝ c w + bit t * (2*inner ℝ c u))/4 := by
  intro c w u
  have h₀ : test B t (test A false x) = 0 := by simp [test,bit,e]
  have h₁ : test A false (test B t x) = (bit t/2) • minus A B x := by
    simp only [minus,test,bit,Bool.false_eq_true,if_false,map_smul,map_add,e]
    module
  have h₂ : test A true (test B t x) = (1/2:ℝ) • (x + bit t • plus A B x) := by
    simp only [plus,test,bit,if_true,map_smul,map_add,e]
    module
  have h₃ : test B t (test A true x) =
      (bit t/2) • minus A B x + (1/2:ℝ) • (x + bit t • plus A B x) := by
    simp only [minus,plus,test,bit,if_true,map_smul,map_add,e]
    module
  constructor
  · rw [diff, h₀,h₁,map_zero,map_smul,norm_zero,norm_smul]
    unfold c
    cases t <;> norm_num [bit,mul_pow] <;> ring
  · rw [diff,h₂,h₃,map_add,map_smul,map_smul,map_add,map_smul]
    change ‖(bit t / 2) • c + (1/2:ℝ) • (u + bit t • w)‖^2 -
      ‖(1/2:ℝ) • (u + bit t • w)‖^2 = _
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      inner_add_right,real_inner_smul_right,norm_smul]
    cases t <;> norm_num [bit,mul_pow] <;> ring

theorem real_max (p q : ℝ) : |p+q| + |p-q| = 2*max |p| |q| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem total (A B : V →ₗ[ℝ] V) (x : V) (e : A x = x) (m : V →ₗ[ℝ] W) :
    let c := m (minus A B x)
    (∑ k, |diff A B x m k|) = (‖c‖^2 + part c (m (plus A B x)) (m x))/2 := by
  have i := split A B x e m true
  have j := split A B x e m false
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,i.1,i.2,j.1,j.2,bit,Bool.false_eq_true,
    if_true,if_false,one_mul,neg_one_mul,← sub_eq_add_neg, abs_div,abs_neg,abs_of_nonneg
      (sq_nonneg ‖m (minus A B x)‖),abs_of_pos (show (0:ℝ)<4 by norm_num),part]
  linarith only [real_max (‖m (minus A B x)‖^2 + 2*inner ℝ (m (minus A B x))
    (m (plus A B x))) (2*inner ℝ (m (minus A B x)) (m x))]

theorem eigen_limit (A B : V →ₗ[ℝ] V) (a : Sign A) (b : Sign B)
    (x : V) (hx : ‖x‖ = 1) (e : A x = x) (M : Y → V →ₗ[ℝ] W)
    (iso : ∀ u v, ∑ y, inner ℝ (M y u) (M y v) = inner ℝ u v)
    {l t r : ℝ} (h : Dual l t r) : tv A B x M ≤ (t+r)/4 := by
  have n (v : V) : ∑ y, ‖M y v‖^2 = ‖v‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using iso v v
  have o : inner ℝ (minus A B x) (plus A B x) = 0 := by
    simp only [minus,plus,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
      inner_add_right,real_inner_self_eq_norm_sq,a.norm,b.norm]
    rw [real_inner_comm (B (A x)) (A (B x))]
    ring
  unfold tv
  simp_rw [total A B x e]
  rw [← sum_div]
  have v := fixed_limit (fun y => M y (minus A B x)) (fun y => M y (plus A B x))
      (fun y => M y x) h (by
        rw [sum_add_distrib,n,n,add_comm,budget A B x a.norm b.norm,hx,one_pow])
      (by rw [n,hx,one_pow]) (by rw [iso,o])
  unfold advantage at v
  linarith only [v]
end
end ModularTime.Swap.Diagonal
