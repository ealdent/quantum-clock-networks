import Frontiers.programmable_measurements.extensions.Mixture
import Mathlib.Order.Interval.Finset.Fin

/-! The hardest ordered rank pattern at fixed d,m is as even as
possible. Zero outcomes are permitted, including when m exceeds d. -/
namespace ProgMenu
open ProgMeas Finset
noncomputable section

variable {d m : ℕ}

abbrev Profile (d m : ℕ) := {z : Fin m → Fin (d+1) // ∑ i, (z i).val = d}

def ranks (p : Profile d m) (j : Fin m) := (p.val j).val

theorem total (p : Profile d m) : ∑ i, ranks p i = d := p.property

def profile {r : Fin m → ℕ} (h : ∑ i, r i = d) : Profile d m :=
  ⟨fun i => ⟨r i, Nat.lt_succ_of_le
    ((single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)⟩, h⟩

theorem recover {r : Fin m → ℕ} (h : ∑ i, r i = d) : ranks (profile h) = r := rfl

variable (d m) [NeZero m]

def cut : Fin m := ⟨d % m, Nat.mod_lt d (NeZero.pos m)⟩

def evenRanks (i : Fin m) := d/m + if i < cut d m then 1 else 0

def exponent := (d^2 - (m*(d/m)^2 + (2*(d/m)+1)*(d%m)))/2

theorem extra (x : ℕ) : (∑ i : Fin m, if i < cut d m then x else 0) = (d%m)*x := by
  have h : univ.filter (fun i => i < cut d m) = Iio (cut d m) := by ext; simp
  rw [← sum_filter, h, sum_const, Fin.card_Iio, smul_eq_mul]
  rfl

theorem even_total : ∑ i, evenRanks d m i = d := by
  simp only [evenRanks, sum_add_distrib, extra, sum_const, card_univ,Fintype.card_fin,
    smul_eq_mul, mul_one]
  exact Nat.div_add_mod d m

theorem even_sq :
    ∑ i, (evenRanks d m i)^2 = m*(d/m)^2 + (2*(d/m)+1)*(d%m) := by
  have e (i : Fin m) : (evenRanks d m i)^2 =
      (d/m)^2 + if i < cut d m then 2*(d/m)+1 else 0 := by
    unfold evenRanks
    split <;> ring
  simp only [e,sum_add_distrib,extra,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [mul_comm (d%m)]

theorem hardest : paramDim d (evenRanks d m) = 2 * exponent d m := by
  have e : paramDim d (evenRanks d m) / 2 = exponent d m := by rw [paramDim,even_sq,exponent]
  rw [← e]
  obtain ⟨k,hk⟩ := paramDim_even (evenRanks d m) (even_total d m)
  omega

theorem integer_step (n t : ℕ) : (2*t+1)*n ≤ n^2 + t*(t+1) := by
  rcases le_or_gt n t with le|gt
  · have a : (0 : ℤ) ≤ ((t:ℤ)-n)*(t+1-n) := mul_nonneg (by omega) (by omega)
    zify; nlinarith
  · have a : (0 : ℤ) ≤ ((n:ℤ)-t)*(n-t-1) := mul_nonneg (by omega) (by omega)
    zify; nlinarith

theorem balanced {r : Fin m → ℕ} (h : ∑ i, r i = d) :
    (∑ i, (evenRanks d m i)^2) ≤ ∑ i, (r i)^2 := by
  let t := d/m
  have e (i : Fin m) : (2*t+1)*evenRanks d m i = (evenRanks d m i)^2 + t*(t+1) := by
    unfold evenRanks t
    split <;> ring
  have a := sum_le_sum (s := univ) (fun i _ => integer_step (r i) t)
  have b := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [← mul_sum,h,sum_add_distrib] at a
  rw [← mul_sum,even_total,sum_add_distrib] at b
  exact Nat.le_of_add_le_add_right (b.symm.trans_le a)

theorem largest (p : Profile d m) :
    paramDim d (ranks p) ≤ 2 * exponent d m := by
  rw [← hardest, paramDim,paramDim]
  exact Nat.sub_le_sub_left (balanced _ _ (total p)) _

def allSharp : Set (Target d m) := {P | ∃ r, (∑ j, r j = d) ∧ IsProjMeas r P}

def simulable : Set (Target d m) := convexHull ℝ (allSharp d m)

omit [NeZero m] in
theorem menu_eq :
    (⋃ p : Profile d m, {A : Target d m | IsProjMeas (ranks p) A}) = allSharp d m := by
  ext A
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_, total p, h⟩
  · rintro ⟨r,h,a⟩
    exact ⟨profile h,a⟩

end
end ProgMenu
