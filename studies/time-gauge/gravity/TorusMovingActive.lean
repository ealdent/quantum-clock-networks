import TorusMovingTail
import TorusOrbitBoundDefect

/-! # Energy bounds for active wave and shear bands -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window domain)
open LatticeCharge (Site idx)
open LatticeAtlas (envelope)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {s c a K : ℝ} {u : Atlas s c}

private theorem threshold {x W B E : ℝ} (ha : 0 < a) (hx : a/16 ≤ x)
    (hW : 0 ≤ W) (he : 0 ≤ E) (h : W * x^2 ≤ B * E) :
    W ≤ max K (B / (a/16)^2) * E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hW).trans h

/-- The momentum term loses one frequency. The same loss suffices for position. -/
private theorem unweight_pair {k m q p B : ℝ} (hk : 1 ≤ k)
    (h : (k * (m*q))^2 + (m*p/k)^2 ≤ B) :
    m^2 * (q^2+p^2) ≤ k^2 * B := by
  have hk₀ := zero_lt_one.trans_le hk
  have hk₂ : 1 ≤ k^2 := one_le_pow₀ hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg k))
  rw [mul_add,mul_add,← mul_pow k (m*p/k),mul_div_cancel₀ _ hk₀.ne',
    mul_pow k,mul_pow m q,mul_pow m p,← mul_assoc (k^2)]
  exact add_le_add (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le hk₂ hk₂)) le_rfl

private theorem four_sq (x y v w : ℝ) :
    (|x| + |y| + (|v| + |w|))^2 ≤ 4 * ((x^2+v^2) + (y^2+w^2)) := by
  rw [add_add_add_comm]
  refine add_sq_le.trans ((mul_le_mul_of_nonneg_left
    (add_le_add add_sq_le add_sq_le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [sq_abs,sq_abs,sq_abs,sq_abs]
  ring

/-- An active site pays its squared envelope at the cost of one squared frequency. -/
theorem active_weight (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ i : Site, a/16 ≤ Osgood.jointGap d z (.inr i) →
        (envelope (idx i 0))^2 ≤ C * TensorForm.K (idx i 0)^2 * energy u d z := by
  obtain ⟨B,_,hb⟩ := weighted_slot_bounds w hk hC
  refine ⟨max K (8*B / (a/16)^2),hk.trans (le_max_left _ _),?_⟩
  intro d hd z hz hr i hi
  let m := envelope (idx i 0)
  let k := TensorForm.K (idx i 0)
  let q := fun b : Fin 2 => d.2.1.2 (idx i b) - z.2.1.2 (idx i b)
  let p := fun b : Fin 2 => d.2.2.2 (idx i b) - z.2.2.2 (idx i b)
  have hslot (b : Fin 2) : m^2 * (q b ^ 2 + p b ^ 2) ≤ k^2 * (B * energy u d z) :=
    unweight_pair (TensorForm.K_ge_one (idx i 0)) (hb d hd z hz hr (idx i b))
  rw [mul_assoc]
  refine threshold w.pos hi (sq_nonneg m)
    (mul_nonneg (sq_nonneg k) (hC d hd z hz hr).pos) ?_
  refine (mul_le_mul_of_nonneg_left (four_sq (q 0) (q 1) (p 0) (p 1))
    (sq_nonneg m)).trans ?_
  rw [mul_left_comm,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hslot 0) (hslot 1))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold k; ring)

/-- An active shear gives a uniform positive lower bound on the energy. -/
theorem active_shear (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ g : Fin 5, a/16 ≤ Osgood.jointGap d z (.inl g) → 1 ≤ C * energy u d z := by
  refine ⟨max K (4*K / (a/16)^2),hk.trans (le_max_left _ _),?_⟩
  intro d hd z hz hr g hg
  have h := hC d hd z hz hr
  obtain ⟨hq,hp⟩ := h.shear_slot g
  refine threshold w.pos hg zero_le_one h.pos ?_
  rw [one_mul]
  change (|qGap d z g| + |pGap d z g|)^2 ≤ _
  refine add_sq_le.trans ?_
  rw [sq_abs,sq_abs]
  exact (mul_le_mul_of_nonneg_left (add_le_add hq hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms active_weight
#print axioms active_shear
end ADM.Quantum.Motion.Moving
