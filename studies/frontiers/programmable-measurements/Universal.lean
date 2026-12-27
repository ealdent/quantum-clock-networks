import Frontiers.programmable_measurements.extensions.Ranks

/-! An unrestricted rank menu, and every mixture of its members, has
the exponent of the single hardest profile. No free side channel.
The target set need not choose one rank pattern before the hardware. -/
namespace ProgMenu
open ProgMeas Finset
noncomputable section

variable (d m : ℕ) [NeZero m]

theorem menu_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ D : ℕ, 1 ≤ D ∧ (D:ℝ) * δ ^ exponent d m ≤ C ∧ Covers (simulable d m) D δ := by
  classical
  let p₀ := profile (even_total d m)
  haveI : Nonempty (Profile d m) := ⟨p₀⟩
  choose C pos price using fun p : Profile d m => universal_upper_bound (ranks p) (total p)
  refine ⟨∑ p, C p, sum_pos (fun p _ => pos p) univ_nonempty, ?_⟩
  intro δ hδ hδ'
  choose D hd count programs using fun p => price p δ hδ hδ'
  refine ⟨∑ p, D p, (hd p₀).trans (single_le_sum (fun i _ => Nat.zero_le (D i))
    (mem_univ p₀)), ?_, ?_⟩
  · rw [Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro p _
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (count p)
    have small : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ'
    have h := pow_le_pow_of_le_one (Real.sqrt_nonneg δ) small (largest d m p)
    rwa [pow_mul, Real.sq_sqrt hδ.le] at h
  · rw [simulable, convexification, ← menu_eq]
    exact combine _ D (fun p => (fixed _).mpr (programs p))

theorem menu_lower :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → Covers (allSharp d m) D δ →
        c ≤ (D:ℝ) * δ ^ exponent d m := by
  obtain ⟨c,_,δ₀,hc,_,hδ,hδ',lo,_⟩ := projective_scaling (evenRanks d m) (even_total d m)
  refine ⟨c,δ₀,hc,hδ,hδ',?_⟩
  rintro D δ h h' ⟨T,t,w⟩
  have a := lo D δ h h' ⟨T,t,fun A ha => w A ⟨_,even_total d m,ha⟩⟩
  rwa [hardest, pow_mul, Real.sq_sqrt h.le] at a

/- Least positive register dimension. We give zero as a sentinel
when coverage is impossible, so minimizing requires an existence proof. -/
open Classical in
def first (p : ℕ → Prop) := if h : ∃ D : ℕ, p D then Nat.find h else 0

def cost {d m : ℕ} (S : Set (Target d m)) (δ : ℝ) : ℕ :=
  first (fun D => 1 ≤ D ∧ Covers S D δ)

theorem first_spec {n : ℕ} (p : ℕ → Prop) (h : p n) :
    p (first p) ∧ first p ≤ n := by
  classical
  have a : ∃ m, p m := ⟨n,h⟩
  rw [first, dif_pos a]
  exact ⟨Nat.find_spec a, Nat.find_min' a h⟩

theorem least {d m D : ℕ} {S : Set (Target d m)} {δ : ℝ}
    (pos : 1 ≤ D) (h : Covers S D δ) :
    1 ≤ cost S δ ∧ Covers S (cost S δ) δ ∧ cost S δ ≤ D := by
  obtain ⟨⟨a,b⟩,c⟩ := first_spec (n := D) (fun n => 1 ≤ n ∧ Covers S n δ) ⟨pos,h⟩
  exact ⟨a,b,c⟩

theorem same_cost {d m : ℕ} (S : Set (Target d m)) (δ : ℝ) :
    cost (convexHull ℝ S) δ = cost S δ := by
  classical
  have eq : (fun n => 1 ≤ n ∧ Covers (convexHull ℝ S) n δ) =
      (fun n => 1 ≤ n ∧ Covers S n δ) := by ext; simp [convexification]
  exact congrArg first eq

theorem menu_scaling :
    ∃ c C δ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        let D := cost (simulable d m) δ
        D = cost (allSharp d m) δ ∧ 1 ≤ D ∧ Covers (simulable d m) D δ ∧
          c ≤ (D:ℝ) * δ ^ exponent d m ∧ (D:ℝ) * δ ^ exponent d m ≤ C := by
  obtain ⟨c,δ₀,hc,hδ₀,h1,lo⟩ := menu_lower d m
  obtain ⟨C,hC,hi⟩ := menu_upper d m
  refine ⟨c,C,δ₀,hc,hC,hδ₀,h1,?_⟩
  intro δ h h'
  obtain ⟨D,p,b,q⟩ := hi δ h (h'.trans h1)
  obtain ⟨j,k,l⟩ := least p q
  exact ⟨same_cost _ _,j,k,lo _ δ h h' ((convexification _).mp k),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (pow_nonneg h.le _)).trans b⟩

theorem no_perfect (hex : 0 < exponent d m) (D : ℕ) :
    ¬ Covers (allSharp d m) D 0 := by
  intro h
  obtain ⟨c,δ₀,hc,h0,h1,lo⟩ := menu_lower d m
  let δ := min δ₀ (c / (D+1 : ℝ))
  have pos : 0 < δ := lt_min h0 (by positivity)
  have le : δ ≤ δ₀ := min_le_left _ _
  have tiny : δ * (D + 1 : ℝ) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have small := (lo D δ pos le (monotone h pos.le)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one pos.le (le.trans h1) hex.ne') (Nat.cast_nonneg _))
  linarith

end
end ProgMenu
