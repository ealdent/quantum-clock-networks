import GowdyVolumeEscapeCrossing

/-! # Explicit concentration estimate in a shrinking area window -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {a b l r t D : ℝ}
open VolumeCurrent
variable (A : Model E)

open VolumeCrossing

theorem Floor.restrict {p q : ℝ} (h : Floor A a b D) (hp : a ≤ p) (hq : q ≤ b) :
    Floor A p q D := fun t ht => h t (Icc_subset_Icc hp hq ht)

theorem clock_error {h : ℝ} (hh : 0 < h) (hl : l ≤ c) (hr : c ≤ r)
    (hD : 0 < D) (hc : Floor A (a-h) (a+h) D)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ 1) :
    ‖x‖^2 - ((crossing A c).μ x).real (Ioc (a-h) (a+h)) ≤
      below A x a l + ‖right r (slice A a x)‖^2 +
        8 * ‖x-cut R x‖ + (r-l)*R^2 / (h*D) := by
  have hm : a-h < a := sub_lt_self _ hh
  have hp : a < a+h := lt_add_of_pos_right _ hh
  have he := crossed_as_early A hm hr hD (Floor.restrict A hc le_rfl hp.le) hR hx
  have hf := crossed_as_late A hp hl hD (Floor.restrict A hc hm.le le_rfl) hR hx
  rw [real_crossed,sub_sub_cancel] at he
  rw [real_waiting,add_sub_cancel_left] at hf
  rw [real_between A c (hm.trans hp).le]
  simp only [div_eq_mul_inv] at he hf ⊢
  linarith only [he,hf]

theorem scaled_error {M s : ℝ} (hs : 0 < s) (hM : 0 < M) (hh : M/s^2 ≤ 1)
    (hl : l ≤ c) (hr : c ≤ r) (hD : 0 < D) (hc : Floor A (a-1) (a+1) (s^2*D))
    (hR : 0 ≤ R) (hx : ‖x‖ = 1) :
    1 - ((crossing A c).μ x).real (Ioc (a-M/s^2) (a+M/s^2)) ≤
      below A x a l + ‖right r (slice A a x)‖^2 +
        8 * ‖x-cut R x‖ + (r-l)*R^2 / (M*D) := by
  have he := clock_error A (a := a) (show 0 < M/s^2 by positivity) hl hr
    (show 0 < s^2*D by positivity) (Floor.restrict A hc (by linarith) (by linarith)) hR hx.le
  rwa [hx,one_pow,show M/s^2*(s^2*D) = M*D by rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]] at he

#print axioms Floor.restrict
#print axioms clock_error
#print axioms scaled_error

end ADM.Gowdy.VolumeEscape
