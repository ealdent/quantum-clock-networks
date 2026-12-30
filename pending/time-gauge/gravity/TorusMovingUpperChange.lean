import TorusMovingUpper

/-! # All terms other than the leading kinetic pairing in a finite step -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Coord frame)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε K : ℝ} {u : Atlas s c}

namespace Upper

private theorem add_bound {k k' r r' t t' w w' g g' x y z a : ℝ}
    (hc : |g'-g| ≤ x) (hm : |t'-t| ≤ y)
    (hr : |r'-r| ≤ z) (hw : |w'-w| ≤ a) :
    |((k'-g'+t'+r'+w')-k') - ((k-g+t+r+w)-k)| ≤ x+y+z+a := by
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hc).2,(abs_le.mp hm).1,(abs_le.mp hr).1,(abs_le.mp hw).1]
  · linarith only [(abs_le.mp hc).1,(abs_le.mp hm).2,(abs_le.mp hr).2,(abs_le.mp hw).2]

private theorem mixed_step {T T' B B' : Tensor R} {D δ m : ℝ}
    (ht : M T' ≤ m) (hd : M (T'-T) ≤ D*δ*m) :
    |avg (pair T' B') - avg (pair T B)| ≤ m*M (B'-B) + D*δ*m*M B := by
  have he : avg (pair T' B') - avg (pair T B) =
      avg (pair T' (B'-B)) + avg (pair (T'-T) B) := by
    rw [pair_sub,sub_pair,map_sub,map_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((M_cs _ _).trans (mul_le_mul_of_nonneg_right ht (M_nonneg _)))
    ((M_cs _ _).trans (mul_le_mul_of_nonneg_right hd (M_nonneg _))))

private theorem linear_price {A D R₀ F δ m v q : ℝ}
    (ha : 0 < A) (hd : 0 < D) (hr : 0 < R₀) (hf : 0 < F)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    A*δ*m^2 + (m*v + D*δ*m*q) + R₀*δ*m^2 + F*(v+δ*q)*m ≤
      (1+A+D+R₀+F)*(v + δ*(q+m))*m := by
  have ht : 0 ≤ (A + D + R₀)*v*m + (1+A+R₀)*δ*m*q + (1+D+F)*δ*m^2 := by positivity
  linarith only [ht]

end Upper

/-- The curvature and metric Taylor remainders, the mixed tensor test
and the shift cost no second derivatives of the position increment.
The two references need not have equal scale. -/
theorem nonkinetic_diff (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      let X := displacement d z
      let B := momentum u d z
      let B' := momentum u d' z'
      let δ := ‖d'-d‖ + ‖z'-z‖
      X = displacement d' z' →
        |(remainder b d' z' - Kinetic b d' z') - (remainder b d z - Kinetic b d z)| ≤
          C*(M (B'-B) + δ*(M B + H1 X))*H1 X := by
  obtain ⟨A,ha,ha'⟩ := Curv.gap_lip_ref b
  obtain ⟨D,hd,hd'⟩ := mixed_diff b
  obtain ⟨R₀,hr,hr'⟩ := rest_diff b
  obtain ⟨F,hf,hf'⟩ := wind_secant b
  have ht : Tendsto (fun p : Duo × Duo => (p.2,p.1))
      (𝓝 (diagonal s,diagonal s)) (𝓝 (diagonal s,diagonal s)) :=
    (continuous_snd.prodMk continuous_fst).tendsto _
  refine ⟨1+A+D+R₀+F,by positivity,?_⟩
  filter_upwards [ht.eventually ha',ht.eventually hd',ht.eventually hr',ht.eventually hf',
    (continuous_snd.tendsto (diagonal s,diagonal s)).eventually (mixed_small b one_pos)]
    with p h₁ h₂ h₃ h₄ h₅ d z d' z' X B B' δ hX
  have hδ : 0 ≤ δ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hz : ‖z'-z‖ ≤ δ := le_add_of_nonneg_left (norm_nonneg _)
  have hp : ‖p.2 - p.1‖ ≤ δ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) hz
  have hm : M X ≤ H1 X := le_add_of_nonneg_right (G_nonneg _)
  have hs : |Curv.gap b d' z' - Curv.gap b d z| ≤ A*δ*H1 X^2 := by
    have he : Curv.X d' z' = Curv.X d z := hX.symm
    have h := h₁ he
    change |_ - _| ≤ A*‖z'-z‖*H1 (Curv.X d' z')^2 at h
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz ha.le)
      (sq_nonneg _))
  have hw : |movingRest b d' z' - movingRest b d z| ≤ R₀*δ*H1 X^2 :=
    (h₃ hX.symm).trans (mul_le_mul (mul_le_mul_of_nonneg_left hz hr.le)
      (pow_le_pow_left₀ (M_nonneg _) hm 2) (sq_nonneg _) (mul_nonneg hr.le hδ))
  have hm₁ : M (mixed b d' z') ≤ H1 X := by
    rw [hX]
    rw [one_mul] at h₅
    exact (le_add_of_nonneg_right (G_nonneg _)).trans h₅
  have hm₂ : M (mixed b d' z' - mixed b d z) ≤ D*δ*H1 X :=
    (h₂ hX.symm).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hd.le) hm
      (M_nonneg _) (mul_nonneg hd.le hδ))
  have hl := (h₄ hX.symm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hz (M_nonneg B))) hf.le) (Shift.size X))
  exact (Upper.add_bound (k:=Kinetic b d z) (k':=Kinetic b d' z') hs
    (Upper.mixed_step (B:=B) (B':=B') hm₁ hm₂) hw hl).trans
    (Upper.linear_price ha hd hr hf hδ (Shift.size X) (M_nonneg _) (M_nonneg _))

#print axioms nonkinetic_diff
end ADM.Quantum.Motion.Moving
