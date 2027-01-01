import TorusGravitonEscapeCount

/-! # Arbitrarily many high-frequency pairs have uniform nonzero squeeze away from time zero -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def floor (a δ : ℝ) := Real.sinh δ / Real.cosh a / 2

theorem floor_pos (a : ℝ) (hd : 0 < δ) : 0 < floor a δ :=
  half_pos (div_pos (Real.sinh_pos_iff.mpr hd) (Real.cosh_pos _))

theorem wave_floor {k : ℝ} (hd : 0 < δ) (h : 2 / floor a δ ≤ |k|)
    (hδ : δ ≤ |t|) (ht : |t| ≤ a) : floor a δ ≤ ‖v k t‖ := by
  have hf := floor_pos a hd
  have hk : 0 < |k| := lt_of_lt_of_le (by positivity) h
  have h₁ : 2 * floor a δ ≤ ‖(-(Real.tanh t : ℂ))‖ := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,Real.tanh_eq_sinh_div_cosh,abs_div,
      Real.abs_sinh,abs_of_pos (Real.cosh_pos _),floor,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (abs_nonneg t)) (Real.sinh_le_sinh.mpr hδ)
      (Real.cosh_pos _) (Real.cosh_le_cosh.mpr (ht.trans (le_abs_self _)))
  have h₂ : ‖v k t - (-(Real.tanh t : ℂ))‖ ≤ floor a δ := by
    refine (v_bound (abs_pos.mp hk) t).trans ((div_le_iff₀ hk).mpr ?_)
    exact (div_le_iff₀' hf).mp h
  rw [norm_sub_rev] at h₂
  linarith only [h₁,h₂,norm_le_norm_sub_add (-(Real.tanh t : ℂ)) (v k t)]

def high (n : ℕ) : Site :=
  (⟨fun k => if k = 0 then (n : ℤ)+1 else 0,by simp [TensorForm.Forward]⟩,0)

theorem high_injective : Function.Injective high := by
  intro n m h
  have hh := congrArg (fun i : Site => i.1.val 0) h
  simpa [high] using hh

theorem high_bound (n : ℕ) : (n:ℝ) ≤ siteFreq (high n) := by
  have h := LatticeAtlas.component_bound (LatticeCharge.idx (high n) 0) 0
  have he : |((LatticeCharge.idx (high n) 0).1.val 0 : ℝ)| = (n:ℝ)+1 := by
    simp only [high,LatticeCharge.idx,if_true,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact abs_of_pos (by positivity)
  rw [he] at h
  exact (le_add_of_nonneg_right zero_le_one).trans h

theorem many (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hd : 0 < δ) (M : ℕ) :
    ∃ S : Finset Site, S.card = M ∧ ∀ i ∈ S, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      floor a δ ≤ ‖v (gain s c i) t‖ := by
  let d := |(-4/c) * Real.exp (-s)|
  have hp : 0 < d := abs_pos.mpr (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne')
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/floor a δ / d)
  let p := fun n => high (J+n)
  have hi : Function.Injective p := by
    intro n m h
    exact Nat.add_left_cancel (high_injective h)
  refine ⟨(Finset.range M).image p,
    (Finset.card_image_of_injective _ hi).trans (Finset.card_range M),?_⟩
  intro i hi t hδ ht
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hi
  refine wave_floor hd ?_ hδ ht
  rw [gain,abs_mul,abs_of_pos (siteFreq_pos _)]
  have h₁ : (J:ℝ) ≤ siteFreq (p n) := (by exact_mod_cast Nat.le_add_right J n :
    (J:ℝ) ≤ ((J+n : ℕ):ℝ)).trans (high_bound _)
  exact ((div_lt_iff₀' hp).mp hJ).le.trans (mul_le_mul_of_nonneg_left h₁ hp.le)

#print axioms floor_pos
#print axioms wave_floor
#print axioms high_bound
#print axioms many

end ADM.Quantum.Osgood.Pair.Escape
