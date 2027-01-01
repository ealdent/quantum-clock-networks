import ClockFlow.GeometricGrid

/-! The covariance of centered doubled angles is nonnegative and
summable in degree. The evaluation direction is a reproducing kernel. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

def feature (q : ℝ) (i : ℕ) := wave (2*i) - q^(2*i) • (1 : ℝ → ℝ)

theorem mass (q : ℝ) (m : ℕ) : expect q m 1 = 1 := by
  have e : (1 : ℝ → ℝ) = wave 0 := by ext; rw [Pi.one_apply,wave]
  rw [e,moments q (Nat.zero_le _),pow_zero]

theorem centered (q : ℝ) (h : 2*i ≤ m) : expect q m (feature q i) = 0 := by
  rw [feature,map_sub,map_smul,mass,moments q h,smul_eq_mul,mul_one,sub_self]

theorem supported {f g : ℝ → ℝ} (q : ℝ) (m : ℕ)
    (a : ∀ x, |x| ≤ 1 → f x = g x) : expect q m f = expect q m g := by
  change mean (m+1) (fun x => density q m x*f x) = mean (m+1) (fun x => density q m x*g x)
  unfold mean
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [a _ (inside _ _)]

theorem mixed (q : ℝ) (a : i ≤ j) (b : i+j ≤ m) :
    expect q m (wave j * wave i) = (q^(j-i)+q^(j+i))/2 := by
  have h := supported (f := wave j*wave i) (g := (1/2:ℝ) • (wave (j-i)+wave (j+i)))
    q m (fun x hx => by
      have w := product_wave hx i (j-i)
      rw [Nat.add_sub_of_le a,show 2*i+(j-i)=j+i by omega] at w
      rw [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,w]
      ring)
  rw [h,map_smul,map_add,moments q (by omega),moments q (by omega),smul_eq_mul]
  ring

theorem reproduce (p : 0 < q) (a : i ≤ j) (b : i+j ≤ m) :
    expect q m (wave j * wave i) = q^j*wave i (pole q) := by
  rw [mixed q a b,pole,exterior p,pow_add]
  have g : q^j = q^(j-i)*q^i := by rw [← pow_add,Nat.sub_add_cancel a]
  rw [g]
  field_simp
  ring

theorem square (q : ℝ) (a : 2*i ≤ m) :
    expect q m (wave i ^ 2) = (1+q^(2*i))/2 := by
  rw [pow_two,mixed q le_rfl (by omega),Nat.sub_self,pow_zero,two_mul]

theorem covariance (q : ℝ) (a : i ≤ j) (b : 2*j+2*i ≤ m) :
    expect q m (feature q j * feature q i) =
      (q^(2*(j-i))-q^(2*(j+i)))/2 := by
  rw [feature,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,centered q (i := i) (by omega),
    feature,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,moments q (show 2*j ≤ m by omega),
    mixed q (show 2*i ≤ 2*j by omega) (by omega),Nat.mul_sub,Nat.mul_add,
    smul_eq_mul,smul_eq_mul,← pow_add,Nat.add_comm (2*i)]
  ring

theorem doubled (q : ℝ) (m i : ℕ) (F : ℝ → ℝ) (z : expect q m F = 0) :
    expect q m (F*wave i^2) = expect q m (F*feature q i)/2 := by
  have h := supported (f := F*wave i^2) (g := (1/2:ℝ) • (F+F*wave (2*i))) q m
    (fun x hx => by
      have w := product_wave hx i 0
      rw [add_zero,add_zero,wave] at w
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      linear_combination F x * w)
  rw [h,map_smul,map_add,z,feature,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,z,smul_zero,
    smul_eq_mul]
  ring

end ClockFlow.Quadrature
