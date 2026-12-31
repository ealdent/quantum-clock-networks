import ModularTime.AreaGeometry

/-! Exact finite-band intersection test, first for shared covariances, then
for common *observed positions*, which permit different underlying shears. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset

variable {ι : Type*} [Fintype ι] {A B : ι → Cov} {w : ι → ℝ} {E : ℝ}

def cost (w : ι → ℝ) (A V : ι → Cov) := ∑ i, w i * (A i).loss (V i)

theorem common_iff (ha : ∀ i, (A i).ground) (hb : ∀ i, (B i).ground)
    (hw : ∀ i, 0 ≤ w i) :
    (∃ V : ι → Cov, (∀ i, (V i).phys) ∧ cost w A V ≤ E ∧ cost w B V ≤ E) ↔
      (∑ i, w i * (A i).price (B i)) ≤ E := by
  constructor
  · rintro ⟨V,hV,h1,h2⟩
    have h : 2*(∑ i, w i * (A i).price (B i)) ≤ cost w A V + cost w B V := by
      unfold cost
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm,← mul_add]
      exact mul_le_mul_of_nonneg_left (lower (ha i) (hb i) (hV i)) (hw i)
    linarith
  · intro h
    refine ⟨fun i => middle (A i) (B i),fun i => (middle_ground (ha i) (hb i)).phys,?_,?_⟩
    · unfold cost; simpa only [(shared (ha _) (hb _)).1] using h
    · unfold cost; simpa only [(shared (ha _) (hb _)).2] using h

/-- Precision r, shear b, uncentered doubled position moment P. -/
def floorLoss (r P : ℝ) := r*P + 1/(r*P) - 2
def squeezed (b P : ℝ) : Cov := ⟨P,1/P+b^2*P,b*P⟩

theorem floor_bound {V : Cov} {r : ℝ} (hr : 0 < r) (b : ℝ) (hv : V.phys) :
    floorLoss r V.P ≤ (ref r b).loss V := by
  rw [ref_loss hr]
  have hp := hv.1
  have hd := hv.2
  unfold det at hd
  unfold floorLoss
  field_simp
  nlinarith only [hd,sq_nonneg (V.R-b*V.P)]

theorem attain {P r : ℝ} (hp : 0 < P) (hr : 0 < r) (b : ℝ) :
    (squeezed b P).ground ∧ (ref r b).loss (squeezed b P) = floorLoss r P := by
  rw [ref_loss hr]
  unfold squeezed floorLoss ground det
  dsimp only
  exact ⟨⟨hp, by field_simp; ring⟩,by field_simp; ring⟩

def floors (w r P : ι → ℝ) := ∑ i, w i * floorLoss (r i) (P i)

/-- A measured power gain G changes the effective precision to r/G. -/
theorem realize {r G U : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hg : ∀ i, 0 < G i) (hu : ∀ i, 0 < U i) (hw : ∀ i, 0 ≤ w i) (b : ι → ℝ) :
    (∃ V : ι → Cov, (∀ i, (V i).phys) ∧ (∀ i, G i*(V i).P = U i) ∧
       cost w (fun i => ref (r i) (b i)) V ≤ E) ↔ floors w (fun i => r i/G i) U ≤ E := by
  have eq (i : ι) : floorLoss (r i/G i) (U i) = floorLoss (r i) (U i/G i) := by
    unfold floorLoss; rw [div_mul_eq_mul_div, mul_div_assoc]
  constructor
  · rintro ⟨V,hv,he,hcost⟩
    apply le_trans _ hcost
    apply sum_le_sum
    intro i _
    have e : U i/G i = (V i).P := (div_eq_iff (hg i).ne').mpr (by rw [← he,mul_comm])
    rw [eq,e]
    exact mul_le_mul_of_nonneg_left (floor_bound (hr i) (b i) (hv i)) (hw i)
  · intro h
    have aux (i : ι) := attain (div_pos (hu i) (hg i)) (hr i) (b i)
    refine ⟨fun i => squeezed (b i) (U i/G i),fun i => (aux i).1.phys,
      fun i => mul_div_cancel₀ _ (hg i).ne',?_⟩
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro i _
    rw [(aux i).2,eq]

theorem common_power_iff {r s : ι → ℝ} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hw : ∀ i, 0 ≤ w i) :
    (∃ U : ι → ℝ, (∀ i, 0 < U i) ∧ floors w r U ≤ E ∧ floors w s U ≤ E) ↔
      (∑ i, w i * (ref (r i) 0).price (ref (s i) 0)) ≤ E := by
  rw [← common_iff (fun i => ref_ground (hr i) 0) (fun i => ref_ground (hs i) 0) hw]
  constructor
  · rintro ⟨U,hU,ha,hb⟩
    refine ⟨fun i => squeezed 0 (U i),fun i => (attain (hU i) (hr i) 0).1.phys,?_,?_⟩
    · unfold cost; simpa only [(attain (hU _) (hr _) 0).2] using ha
    · unfold cost; simpa only [(attain (hU _) (hs _) 0).2] using hb
  · rintro ⟨V,hV,ha,hb⟩
    refine ⟨fun i => (V i).P,fun i => (hV i).1,?_,?_⟩
    · exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (floor_bound (hr i) 0 (hV i)) (hw i))).trans ha
    · exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (floor_bound (hs i) 0 (hV i)) (hw i))).trans hb

theorem price_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (ref r 0).price (ref s 0) = √(r/s) + √(s/r) - 2 := by
  unfold price
  rw [ref_gap hr hs]
  have hsqrt : √(r/s) * √(s/r) = 1 := by
    rw [← Real.sqrt_mul (by positivity),show (r/s)*(s/r) = 1 by field_simp,Real.sqrt_one]
  have he : (√(r/s) + √(s/r))^2 = 4 + ((r-s)^2 + (0-0)^2)/(r*s) := by
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_assoc,hsqrt]
    field_simp
    ring
  rw [← he,Real.sqrt_sq (by positivity)]

end ModularTime.Gowdy.Cov
