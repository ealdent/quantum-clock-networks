import GowdyVolumeGramTime

/-! # Joint control in log area and two momenta -/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}

variable {p q : ℝ}

omit [CompleteSpace E] in
theorem pair_difference {x y z w : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪x,y⟫_ℂ - ⟪z,w⟫_ℂ‖ ≤ ‖x-z‖ + ‖y-w‖ := by
  have h : ⟪x,y⟫_ℂ - ⟪z,w⟫_ℂ = ⟪x-z,y⟫_ℂ + ⟪z,y-w⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [hy,mul_one] using norm_inner_le_norm (𝕜 := ℂ) (x-z) y
  · simpa only [hz,one_mul] using norm_inner_le_norm (𝕜 := ℂ) z (y-w)

theorem momentum_bound (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D) (hs : 0 < s)
    (hk : s ≤ k) (hl : s ≤ l) (hp : s ≤ p) (hq : s ≤ q) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖K A v t k l - K A v t p q‖ ≤
      Real.sqrt (2 * ceiling D h * |k-p| * |t|) +
      Real.sqrt (2 * ceiling D h * |l-q| * |t|) := by
  unfold K
  exact (pair_difference ((wave_norm A v t l).trans hn) ((wave_norm A v t p).trans hn)).trans
    (add_le_add (wave_distance A v hh ht hD hs hk hp hn hi)
      (wave_distance A v hh ht hD hs hl hq hn hi))

theorem joint (hh : 0 ≤ h) (ht : t ≤ h) (hu : u ≤ h) (hD : 0 ≤ D)
    (hs : 0 < s) (hk : s ≤ k) (hl : s ≤ l) (hp : s ≤ p) (hq : s ≤ q)
    (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖K A v t k l - K A v u p q‖ ≤
      ceiling D h * |k-l| * |t-u| +
      (Real.sqrt (2 * ceiling D h * |k-p| * |u|) +
        Real.sqrt (2 * ceiling D h * |l-q| * |u|)) := by
  have he := dist_triangle (K A v t k l) (K A v u k l) (K A v u p q)
  simp only [dist_eq_norm] at he
  exact he.trans (add_le_add (time_bound A v hh ht hu hD hs hk hl hn hi)
    (momentum_bound A v hh hu hD hs hk hl hp hq hn hi))

/-- A modulus in offset coordinates that is independent of the carrier. -/
def variation (D : ℝ) (x y : ℝ × ℝ × ℝ) :=
  let L := ceiling D (|x.1|+|y.1|)
  L * |x.2.1 - x.2.2| * |x.1-y.1| +
    (Real.sqrt (2 * L * |x.2.1-y.2.1| * |y.1|) +
      Real.sqrt (2 * L * |x.2.2-y.2.2| * |y.1|))

theorem variation_cont (D : ℝ) (x : ℝ × ℝ × ℝ) : Continuous (variation D x) := by
  unfold variation ceiling
  fun_prop

theorem variation_self (D : ℝ) (x : ℝ × ℝ × ℝ) : variation D x x = 0 := by
  simp [variation]

theorem offset_bound {a : ℝ} (hD : 0 ≤ D) (hs : 0 < s)
    (hk : s ≤ a+k) (hl : s ≤ a+l) (hp : s ≤ a+p) (hq : s ≤ a+q)
    (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) (t u : ℝ) :
    ‖K A v t (a+k) (a+l) - K A v u (a+p) (a+q)‖ ≤ variation D (t,k,l) (u,p,q) := by
  have ht : t ≤ |t|+|u| := (le_abs_self t).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hu : u ≤ |t|+|u| := (le_abs_self u).trans (le_add_of_nonneg_left (abs_nonneg _))
  have he := joint A v (by positivity : 0 ≤ |t|+|u|) ht hu hD hs hk hl hp hq hn hi
  simpa only [add_sub_add_left_eq_sub,variation] using he

theorem offsets (hD : 0 ≤ D) (hs : 0 < s)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) (t u : ℝ) :
    ‖K A v t (s+k) (s+l) - K A v u (s+p) (s+q)‖ ≤ variation D (t,k,l) (u,p,q) :=
  offset_bound A v hD hs (le_add_of_nonneg_right hk) (le_add_of_nonneg_right hl)
    (le_add_of_nonneg_right hp) (le_add_of_nonneg_right hq) hn hi t u

theorem signed_offsets (hD : 0 ≤ D) (hs : 0 < s)
    (hk : -(s/2) ≤ k) (hl : -(s/2) ≤ l) (hp : -(s/2) ≤ p) (hq : -(s/2) ≤ q)
    (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) (t u : ℝ) :
    ‖K A v t (s+k) (s+l) - K A v u (s+p) (s+q)‖ ≤ variation (4*D) (t,k,l) (u,p,q) := by
  have he : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ 4*D*(s/2)^2 := hi.trans_eq (by ring)
  exact offset_bound A v (by positivity) (by positivity : 0 < s/2)
    (by linarith) (by linarith) (by linarith) (by linarith) hn he t u


#print axioms pair_difference
#print axioms momentum_bound
#print axioms joint
#print axioms variation
#print axioms variation_cont
#print axioms variation_self
#print axioms offset_bound
#print axioms offsets
#print axioms signed_offsets
end ADM.Gowdy.VolumeGram
