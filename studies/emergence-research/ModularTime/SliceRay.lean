import ModularTime.SliceLift

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ} {Z F G : ℕ → ℂ} {d a b : ℝ}

theorem rotate (w z : ℂ) (p : ‖w‖ = 1) : z * conj w * w = z := by
  rw [mul_assoc,mul_comm (conj w),Complex.mul_conj',p]
  simp

theorem choose_angles (start : Z 0 = 1) (u : ∀ i, ‖Z i‖ = 1)
    (s : ∀ i, i < N → ‖Z (i+1)-phase b*Z i‖ ≤ 1/4) :
    ∃ v : ℕ → ℝ, v 0 = 0 ∧ (∀ i, i < N → |v (i+1)-v i| ≤ π/8) ∧
      ∀ i, phase (v i + i*b) = Z i := by
  have h (i : ℕ) := step_arc (z := Z (i+1)*conj (phase b*Z i))
    (by simp [u,modulus])
  choose r hr kr using h
  refine ⟨fun i => ∑ j ∈ range i, r j,by simp,?_,?_⟩
  · intro i hi
    dsimp only
    rw [sum_range_succ,add_sub_cancel_left]
    have e := kr i
    rw [remove (by simp [u,modulus] : ‖phase b*Z i‖ = 1)] at e
    linarith [mul_le_mul_of_nonneg_left (s i hi) pi_pos.le]
  intro i
  dsimp only
  induction i with
  | zero => simp [start,phase]
  | succ i ih =>
    rw [sum_range_succ,Nat.cast_succ,
      show (∑ j ∈ range i, r j)+r i+((i:ℝ)+1)*b =
        r i + (b + ((∑ j ∈ range i, r j)+i*b)) by ring,phase_add,hr,
      phase_add,ih,rotate _ _ (by simp [modulus,u])]

theorem ray_test (n : 0 < N) (d₀ : 0 ≤ d) (d₁ : d ≤ 1/4)
    (start : Z 0 = 1) (u : ∀ i, ‖Z i‖ = 1)
    (s : ∀ i, i < N → ‖Z (i+1)-phase b*Z i‖ ≤ 1/4)
    (e : ∀ i j, sampled N i j → ‖tri Z i j-1‖ ≤ 2*d) :
    ∃ c : ℝ, ∀ i, i ≤ N → ‖Z i - phase (i*c)‖ ≤ 3*(π*d) := by
  obtain ⟨v,h,g,w⟩ := choose_angles start u s
  have q : ∀ i j, sampled N i j → ‖phase (v i+v j-v (i+j))-1‖ ≤ 2*d := by
    intro i j r
    have y := e i j r
    rw [tri,← w,← w,← w,conj_phase,← phase_add,← phase_add,Nat.cast_add] at y
    convert y using 4
    ring
  refine ⟨(v N/N)+b,fun i hi => ?_⟩
  rw [← w,← remove (modulus _),conj_phase,← phase_add,
    show v i+(i:ℝ)*b+ -(i*(v N/N+b))=v i-i*(v N/N) by ring]
  exact (Split.short _).trans (straighten n d₀ d₁ h g q i hi)

def combine (F G : ℕ → ℂ) (i : ℕ) := ray (F i)*conj (ray (G i))

theorem combined_unit (F G : ℕ → ℂ) (i : ℕ) : ‖combine F G i‖ = 1 := by
  simp [combine,unit]

theorem normal_tri (F : ℕ → ℂ) (i j : ℕ) (p : 0 < ‖tri F i j‖) :
    ray (tri F i j) = ray (F i)*ray (F j)*conj (ray (F (i+j))) := by
  have q : F i * F j ≠ 0 ∧ conj (F (i+j)) ≠ 0 :=
    mul_ne_zero_iff.mp (norm_pos_iff.mp p)
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp q.1
  have w := norm_pos_iff.mpr q.2
  rw [tri,ray_mul (norm_pos_iff.mpr q.1) w,ray_mul (norm_pos_iff.mpr l)
    (norm_pos_iff.mpr r),ray_conj _ (by simpa using w)]

theorem combined_tri (h : Fits N F G a d) (i j : ℕ) (t : sampled N i j) :
    ‖tri (combine F G) i j-1‖ ≤ 2*d := by
  have p := h.ample i j t
  have q := h.ample' i j t
  rw [show tri (combine F G) i j = ray (tri F i j) * conj (ray (tri G i j)) by
    rw [normal_tri _ _ _ (h.str.trans_le p), normal_tri _ _ _ (h.str.trans_le q)]
    simp only [tri,combine,map_mul]
    ring,remove (unit _)]
  exact normalized h.str p (h.tests _ _ t)
end
end ModularTime.Slices
