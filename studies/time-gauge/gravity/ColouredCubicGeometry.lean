import WhiteCubicLattice

/-! # Exact dyadic counting on the three-dimensional torus

An ordered pair determines the third Fourier momentum by conservation.
The zero mode lies in the first shell. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


abbrev Pair := Label × Label

def last (p : Pair) : Label := -(p.1 + p.2)

def radius (k : Label) : ℕ := max 1 (Finset.univ.sup (fun i => (k i).natAbs))
def level (k : Label) : ℕ := Nat.log 2 (radius k)
def shell (p : Pair) : ℕ := max (max (level p.1) (level p.2)) (level (last p))

theorem radius_pos (k : Label) : 0 < radius k :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem level_le (k : Label) (n : ℕ) :
    level k ≤ n ↔ ∀ i, -(2:ℤ)^(n+1) < k i ∧ k i < 2^(n+1) := by
  have p : 1 < (2:ℕ)^(n+1) := one_lt_pow₀ (by decide) (by omega)
  rw [level,←Nat.lt_succ_iff,Nat.log_lt_iff_lt_pow (by decide) (radius_pos k).ne',
    radius,max_lt_iff,and_iff_right p,
    Finset.sup_lt_iff (show (⊥:ℕ) < 2^(n+1) from zero_lt_one.trans p)]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
  norm_cast

theorem shell_bounds (p : Pair) (n : ℕ) :
    shell p ≤ n ↔ (level p.1 ≤ n ∧ level p.2 ≤ n) ∧ level (last p) ≤ n := by
  rw [shell,max_le_iff,max_le_iff]

/-- A containing cube for single momenta of all levels up to n. -/
def ball (n : ℕ) : Finset Label :=
  Fintype.piFinset fun _ => Finset.Ico (-(2:ℤ)^(n+1)) (2^(n+1))

theorem mem_ball {k : Label} {n : ℕ} (hk : level k ≤ n) : k ∈ ball n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨l,h⟩ := (level_le k n).mp hk i
  exact Finset.mem_Ico.mpr ⟨l.le,h⟩

theorem ball_card (n : ℕ) : (ball n).card = 64*8^n := by
  have e : ((2:ℤ)^(n+1) - -(2:ℤ)^(n+1)).toNat = 4*2^n := by
    rw [show (2:ℤ)^(n+1) - -(2:ℤ)^(n+1) = 4*2^n by ring]
    norm_cast
  rw [ball,Fintype.card_piFinset]
  simp only [Int.card_Ico,e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_pow,←pow_mul,Nat.mul_comm n, pow_mul]
  norm_num

/-- The two free momenta run through opposite cubes. There are exactly
64ⁿ such pairs in shell n, without requiring a lower bound on the third. -/
def octant (n : ℕ) : Finset Label :=
  Fintype.piFinset fun _ => Finset.Ico ((2:ℤ)^n) (2^(n+1))

def patch (n : ℕ) : Finset Pair :=
  (octant n ×ˢ octant n).image fun p => (p.1,-p.2)

theorem patch_card (n : ℕ) : (patch n).card = 64^n := by
  have e : ((2:ℤ)^(n+1) - (2:ℤ)^n).toNat = 2^n := by
    rw [pow_succ,show (2:ℤ)^n * 2 - 2^n = 2^n by ring]
    norm_cast
  have u : (octant n).card = 8^n := by
    rw [octant,Fintype.card_piFinset]
    simp only [Int.card_Ico,e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [←pow_mul,Nat.mul_comm n,pow_mul]
    norm_num
  rw [patch,Finset.card_image_of_injective,Finset.card_product,u,←mul_pow]
  · norm_num
  · intro p q h
    obtain ⟨u,v⟩ := Prod.mk.inj h
    exact Prod.ext u (neg_injective v)

theorem shell_patch {p : Pair} {n : ℕ} (hp : p ∈ patch n) : shell p = n := by
  obtain ⟨⟨k,l⟩,he,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hk,hl⟩ := Finset.mem_product.mp he
  have h (i : Fin 3) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk i)
  have g (i : Fin 3) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hl i)
  have u : level k = n := by
    apply le_antisymm
    · apply (level_le k n).mpr
      intro i
      exact ⟨lt_of_lt_of_le (by
        have hp : 0 < (2:ℤ)^n := by positivity
        rw [pow_succ]
        omega)
        (h i).1,(h i).2⟩
    · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (radius_pos k).ne').mpr
      have b : (k 0).natAbs ≤ radius k :=
        le_max_of_le_right (Finset.le_sup (f:=fun i => (k i).natAbs) (Finset.mem_univ (0:Fin 3)))
      have a := (h 0).1
      rw [←Int.ofNat_le,Int.natCast_natAbs] at b
      have e : (2:ℤ)^n ≤ (radius k:ℤ) := a.trans ((le_abs_self _).trans b)
      exact_mod_cast e
  have t : ∀ i, (2:ℤ)^n ≤ k i ∧ k i < 2^(n+1) ∧ 2^n ≤ l i ∧ l i < 2^(n+1) :=
    fun i => ⟨(h i).1,(h i).2,g i⟩
  apply le_antisymm
  · rw [shell_bounds]
    refine ⟨⟨u.le,(level_le _ n).mpr ?_⟩,(level_le _ n).mpr ?_⟩
    · intro i
      change -(2:ℤ)^(n+1) < -l i ∧ -l i < 2^(n+1)
      have := t i
      have : 0 < (2:ℤ)^n := by positivity
      omega
    · intro i
      simp only [last,Pi.neg_apply,Pi.add_apply]
      have := t i
      have : 0 < (2:ℤ)^n := by positivity
      omega
  · exact le_trans u.ge (le_trans (le_max_left _ _) (le_max_left _ _))

#print axioms level_le
#print axioms ball_card
#print axioms patch_card
#print axioms shell_patch
end ADM.Quantum.HalfFock.ColouredCubic
