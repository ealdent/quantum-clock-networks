import ModularTime.AreaClockFlag

/-! Weighted finite clocks. After undoing the evolution, a link charges
the squared difference of amplitudes. The least cost of a scalar
excursion at a prescribed mark controls point evaluation. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real Set
set_option maxHeartbeats 1100000

structure Network (V H : Type*) [Fintype V] where
  prob : V → ℝ
  src : H → V
  dst : H → V
  weight : H → ℝ
  positive : ∀ i, 0 < prob i
  normalized : ∑ i, prob i = 1
  links : ∀ h, 0 ≤ weight h

variable {V H : Type*} [Fintype V] [Fintype H] (G : Network V H)
variable {a b : ℝ}

def mass (f : V → ℝ) := ∑ i, G.prob i*(f i)^2

def motion (f : V → ℝ) := ∑ h, G.weight h*(f (G.src h)-f (G.dst h))^2

def form (a b : ℝ) (f : V → ℝ) := a * mass G f + b * motion G f

omit [Fintype H] in
theorem mass_nonneg (f : V → ℝ) : 0 ≤ mass G f :=
  sum_nonneg (fun i _ => mul_nonneg (G.positive i).le (sq_nonneg _))

theorem motion_nonneg (f : V → ℝ) : 0 ≤ motion G f :=
  sum_nonneg (fun h _ => mul_nonneg (G.links h) (sq_nonneg _))

omit [Fintype H] in
theorem mass_const : mass G 1 = 1 := by simp [mass,G.normalized]

theorem motion_const : motion G 1 = 0 := by simp [motion]

def pinned (r : V) : Set (V → ℝ) := Icc 0 1 ∩ {f | f r = 1}

omit [Fintype V] in
theorem constant_mem (r : V) : (1 : V → ℝ) ∈ pinned r :=
  ⟨⟨zero_le_one,le_rfl⟩,rfl⟩

theorem attained (r : V) (a b : ℝ) :
    ∃ f ∈ pinned r, IsMinOn (form G a b) (pinned r) f := by
  have hc : IsCompact (pinned r) :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_apply r) continuous_const)
  have hf : Continuous (form G a b) := by
    unfold form motion mass
    fun_prop
  exact hc.exists_isMinOn ⟨1,constant_mem r⟩ hf.continuousOn

def peak (r : V) (a b : ℝ) := Classical.choose (attained G r a b)

def price (r : V) (a b : ℝ) := form G a b (peak G r a b)

theorem peak_mem (r : V) (a b : ℝ) : peak G r a b ∈ pinned r :=
  (Classical.choose_spec (attained G r a b)).1

theorem price_le (r : V) (a b : ℝ) {f : V → ℝ} (hf : f ∈ pinned r) :
    price G r a b ≤ form G a b f :=
  (Classical.choose_spec (attained G r a b)).2 hf

theorem price_bounds (r : V) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * G.prob r ≤ price G r a b ∧ price G r a b ≤ a := by
  constructor
  · let f := peak G r a b
    have hp : f r = 1 := (peak_mem G r a b).2
    have h : G.prob r * (f r)^2 ≤ mass G f :=
      single_le_sum (f:=fun i => G.prob i*(f i)^2)
        (fun i _ => mul_nonneg (G.positive i).le (sq_nonneg _)) (mem_univ r)
    rw [hp,one_pow,mul_one] at h
    exact (mul_le_mul_of_nonneg_left h ha).trans
      (le_add_of_nonneg_right (mul_nonneg hb (motion_nonneg G f)))
  · have h := price_le G r a b (constant_mem r)
    rwa [form,mass_const,motion_const,mul_one,mul_zero,add_zero] at h

def clip (x : ℝ) := max 0 (min 1 x)

theorem clip_sq (x y : ℝ) : (clip x-clip y)^2 ≤ (x-y)^2 := by
  suffices |clip x-clip y| ≤ |x-y| from sq_le_sq.mpr this
  unfold clip
  rw [abs_sub_le_iff]
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;>
    linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem clamp (r : V) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : V → ℝ) (h : f r = 1) :
    price G r a b ≤ form G a b f := by
  have hm : (fun i => clip (f i)) ∈ pinned r := by
    refine ⟨⟨fun i => le_max_left _ _,fun i => max_le zero_le_one (min_le_left _ _)⟩,?_⟩
    change clip (f r) = 1
    simp [clip,h]
  apply (price_le G r a b hm).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ha
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (G.positive i).le
    simpa only [show clip 0 = 0 by simp [clip],sub_zero] using clip_sq (f i) 0
  · apply mul_le_mul_of_nonneg_left _ hb
    exact sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (clip_sq _ _) (G.links h))

theorem point (r : V) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : V → ℝ) :
    price G r a b * (f r)^2 ≤ form G a b f := by
  by_cases hr : f r = 0
  · rw [hr,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact add_nonneg (mul_nonneg ha (mass_nonneg G f)) (mul_nonneg hb (motion_nonneg G f))
  have h := clamp G r ha hb (fun i => f i/f r) (div_self hr)
  simp only [form,mass,motion,← sub_div,div_pow,← mul_div_assoc,← sum_div,← add_div] at h
  exact (le_div_iff₀ (sq_pos_of_ne_zero hr)).mp h

end ModularTime.Gowdy.ClockGraph
