import GowdyVolumeUVModePair

/-! # Translation invariance for finite collections of harmonics

A common angle rotates the nth cosine and sine pair with weight n+1.
Pairwise balance implies global invariance, including for superpositions
that need not factor over the modes. No converse for a sum of charges is
used, since nonzero charges can cancel between different modes. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

abbrev Configuration := ℕ → ℕ × ℕ
abbrev Coefficients := Configuration → ℂ

def slice (n : ℕ) (x : Coefficients) (p : Configuration) : Series :=
  fun q => x (Function.update p n q)

def BalancedOn (S : Finset ℕ) (x : Coefficients) : Prop :=
  ∀ p, x p ≠ 0 → ∀ n ∈ S, (p n).1 = (p n).2

def totalCharge (S : Finset ℕ) (x : Coefficients) : Coefficients :=
  fun p => ∑ n ∈ S, ((n:ℂ)+1) * charge (slice n x p) (p n)

def totalH (S : Finset ℕ) (k b : ℝ) (x : Coefficients) : Coefficients :=
  fun p => ∑ n ∈ S, H k n b (slice n x p) (p n)

def momentum (S : Finset ℕ) (p : Configuration) : ℝ :=
  ∑ n ∈ S, ((n:ℝ)+1) * (((p n).1:ℝ)-(p n).2)

def translate (S : Finset ℕ) (θ : ℝ) (x : Coefficients) : Coefficients :=
  fun p => Complex.exp (-I * (θ:ℂ) * (momentum S p:ℂ)) * x p

theorem totalCharge_apply (S : Finset ℕ) (x : Coefficients) (p : Configuration) :
    totalCharge S x p = (momentum S p:ℂ) * x p := by
  rw [totalCharge,momentum,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  have he : charge (slice n x p) (p n) =
      (((p n).1:ℂ)-(p n).2) * x p := by
    have hh := charge_apply (slice n x p) (p n).1 (p n).2
    simpa only [Prod.mk.eta,slice,Function.update_eq_self] using hh
  rw [he]
  push_cast
  ring

theorem translate_deriv (S : Finset ℕ) (x : Coefficients) (p : Configuration) :
    HasDerivAt (fun θ => translate S θ x p) (-I * totalCharge S x p) 0 := by
  have h := (((((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (-I)).mul_const
    (momentum S p:ℂ)).cexp).mul_const (x p)
  refine h.congr_deriv ?_
  rw [totalCharge_apply,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,Complex.ofReal_one]
  ring

variable {S : Finset ℕ} {x : Coefficients} {n : ℕ}

theorem BalancedOn.slice_balanced (hx : BalancedOn S x) (hn : n ∈ S) (p : Configuration) :
    Balanced (slice n x p) := by
  intro i j hij
  by_contra h
  have he := hx (Function.update p n (i,j)) h n hn
  exact hij (by simpa only [Function.update_self] using he)

theorem BalancedOn.totalCharge_eq (hx : BalancedOn S x) : totalCharge S x = 0 := by
  funext p
  apply Finset.sum_eq_zero
  intro n hn
  rw [(charge_zero_iff _).mpr (hx.slice_balanced hn p),Pi.zero_apply,mul_zero]

theorem BalancedOn.translate_eq (hx : BalancedOn S x) (θ : ℝ) : translate S θ x = x := by
  funext p
  by_cases hp : x p = 0
  · rw [translate,hp,mul_zero]
  have he : momentum S p = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hx p hp n hn,sub_self,mul_zero]
  rw [translate,he,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]

theorem BalancedOn.local_sum (hx : BalancedOn S x) (A : ℕ → Op)
    (ha : ∀ i ∈ S, ∀ y, Balanced y → Balanced (A i y)) :
    BalancedOn S (fun p => ∑ n ∈ S, A n (slice n x p) (p n)) := by
  intro p hp i hi
  by_contra he
  apply hp
  apply Finset.sum_eq_zero
  intro n hn
  by_cases h : i = n
  · subst n
    exact ha i hi _ (hx.slice_balanced hi p) (p i).1 (p i).2 he
  have hz : slice n x p = 0 := by
    funext q
    change x (Function.update p n q) = 0
    by_contra hq
    have hd := hx _ hq i hi
    rw [Function.update_of_ne h] at hd
    exact he hd
  rw [hz,map_zero,Pi.zero_apply]

theorem BalancedOn.totalH (hx : BalancedOn S x) (k b : ℝ) :
    BalancedOn S (totalH S k b x) :=
  hx.local_sum (fun n => H k n b) (fun i _ _ hi => H_balanced k i b hi)

/-- A product of balanced single-mode coefficients, with no norm assumption. -/
theorem balanced_product {f : ℕ → Series} (hf : ∀ n ∈ S, Balanced (f n)) :
    BalancedOn S (fun p => ∏ n ∈ S, f n (p n)) := by
  intro p hp n hn
  by_contra he
  apply hp
  apply Finset.prod_eq_zero hn
  exact hf n hn (p n).1 (p n).2 he

theorem balanced_diagonal_product (S : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    BalancedOn S (fun p => ∏ n ∈ S, diagonal (c n) (p n)) :=
  balanced_product (f := fun n => diagonal (c n)) (fun n _ => diagonal_balanced (c n))

#print axioms Configuration
#print axioms Coefficients
#print axioms slice
#print axioms BalancedOn
#print axioms totalCharge
#print axioms totalH
#print axioms momentum
#print axioms translate
#print axioms totalCharge_apply
#print axioms translate_deriv
#print axioms BalancedOn.slice_balanced
#print axioms BalancedOn.totalCharge_eq
#print axioms BalancedOn.translate_eq
#print axioms BalancedOn.local_sum
#print axioms BalancedOn.totalH
#print axioms balanced_product
#print axioms balanced_diagonal_product

end ADM.Gowdy.VolumeUV.Mode
