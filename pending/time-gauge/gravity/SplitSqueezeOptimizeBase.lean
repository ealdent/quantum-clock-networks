import SplitSqueezeBandSize

/-! # A lower bound on the fluctuation scale for prescribed commutator strength -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit Filter FlatPair
open scoped Topology
set_option maxHeartbeats 770000
set_option maxRecDepth 2400
variable {n : ℕ} {d r η : ℝ}

def speed (n : ℕ) (η : ℝ) : ℝ :=
  rate n * (1 + η * ((n+1:ℕ):ℝ)^2)

def bestRatio (n : ℕ) (η : ℝ) : ℝ :=
  ((n+1:ℕ):ℝ) * (1 + η * ((n+1:ℕ):ℝ)^2)

def bestWidth (n : ℕ) (η : ℝ) : ℝ :=
  Real.sqrt (η / bestRatio n η)

theorem rate_pos (n : ℕ) : 0 < rate n :=
  mul_pos (Real.sqrt_pos.mpr (count_pos n)) (by positivity)

theorem speed_pos (n : ℕ) (hη : 0 < η) : 0 < speed n η :=
  mul_pos (rate_pos n) (by positivity)

theorem rate_le_speed (n : ℕ) (hη : 0 ≤ η) : rate n ≤ speed n η :=
  le_mul_of_one_le_right (rate_pos n).le (le_add_of_nonneg_right (by positivity))

theorem speed_top {α : Type*} {l : Filter α} {s : α → ℕ} {p : α → ℝ}
    (hs : Tendsto s l atTop) (hp : ∀ᶠ i in l, 0 < p i) :
    Tendsto (fun i => speed (s i) (p i)) l atTop :=
  tendsto_atTop_mono' l (hp.mono fun i hi => rate_le_speed (s i) hi.le) (rate_top.comp hs)

theorem scaled_product (n : ℕ) (h : d^2 * r = η) :
    density n d * (r / ((n+1:ℕ):ℝ)) = η * ((n+1:ℕ):ℝ)^2 := by
  rw [←h,density,count]
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  field_simp

theorem scaled_size (n : ℕ) (hd : d ≠ 0) (hr : 0 < r) (h : d^2 * r = η) :
    size n d r / η = rate n * ((1 + (density n d)^3) / (r / ((n+1:ℕ):ℝ)) +
      (r / ((n+1:ℕ):ℝ)) * (1 + (density n d)^4)) := by
  rw [←h,size,cost,kineticCost,rate]
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  field_simp

private theorem lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    1 + x * y ≤ (1+x^3)/y + y * (1+x^4) := by
  have hi : 0 ≤ x^3 + (y-1)^2/2 + 1/2 +
      y^2 * ((x^2-1/2)^2 + (x-1/2)^2) := by positivity
  field_simp
  linarith only [hi]

theorem speed_le_of_product (n : ℕ) (hd : d ≠ 0) (hr : 0 < r) (h : d^2 * r = η) :
    speed n η ≤ size n d r / η := by
  rw [speed,scaled_size n hd hr h,←scaled_product n h]
  exact mul_le_mul_of_nonneg_left (lower (density_nonneg n d) (by positivity)) (rate_pos n).le

theorem speed_le (n : ℕ) (hd : 0 < d) (hr : 0 < r) (h : d^2 * r = η) :
    speed n η ≤ size n d r / η :=
  speed_le_of_product n hd.ne' hr h

#print axioms speed
#print axioms bestRatio
#print axioms bestWidth
#print axioms rate_pos
#print axioms speed_pos
#print axioms rate_le_speed
#print axioms speed_top
#print axioms scaled_product
#print axioms scaled_size
#print axioms speed_le_of_product
#print axioms speed_le
end ADM.Split.Squeeze.Band
