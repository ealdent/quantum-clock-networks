import ModularTime.AreaAmbiguity
import ModularTime.AreaDomains

/-! Raw canonical data subject to unknown reciprocal position and momentum
gains. The orbit of a pure covariance is determined by its cross moment.
For a mixed input the least expensive representative has determinant one. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 800000

variable {A B V : Cov} {a b c r : ℝ}

def width (a : ℝ) := √(1+a^2)
def axis (a : ℝ) : Cov := ⟨width a, width a, -a⟩
def normalize (V : Cov) := axis (-V.R)
def scale (r : ℝ) (A : Cov) : Cov := ⟨r*A.P,A.Q/r,A.R⟩
def move (r z : ℝ) (A : Cov) : Cov :=
  ⟨r*A.P,(A.Q-2*z*A.R+z^2*A.P)/r,A.R-z*A.P⟩

theorem width_pos (a : ℝ) : 0 < width a := by unfold width; positivity
theorem width_sq (a : ℝ) : width a ^ 2 = 1+a^2 := Real.sq_sqrt (by positivity)
theorem axis_ground (a : ℝ) : (axis a).ground := by
  refine ⟨width_pos a,?_⟩
  simp [axis,det,← sq,width_sq]

theorem move_ground (hr : 0 < r) (z : ℝ) (ha : A.ground) :
    (move r z A).ground := by
  refine ⟨mul_pos hr ha.1,?_⟩
  rw [← ha.2]
  unfold det move
  dsimp only
  field_simp
  ring

theorem move_loss (hr : 0 < r) (z : ℝ) (A B : Cov) :
    (move r z A).loss (move r z B) = A.loss B := by
  unfold loss form move
  dsimp only
  field_simp
  ring

theorem choose_scale (ha : A.ground) :
    ∃ r > 0, scale r A = normalize A := by
  have hp := ha.1
  have hw := width_pos (-A.R)
  have hd := ha.2
  unfold det at hd
  refine ⟨width (-A.R)/A.P,by positivity,?_⟩
  unfold scale normalize axis
  rw [div_mul_cancel₀ _ hp.ne',neg_neg]
  congr 1
  field_simp
  nlinarith only [width_sq (-A.R),hd]

theorem normalize_le (ha : A.ground) (hv : V.phys) :
    (normalize A).loss (normalize V) ≤ A.loss V := by
  have ha' := ha.2
  have hv' := hv.2
  unfold det at ha' hv'
  have hp := ha.1
  have hvp := hv.1
  have hq : 0 < A.Q := pos_of_mul_pos_right (by nlinarith [sq_nonneg A.R] : 0 < A.P*A.Q) hp.le
  have hvq : 0 < V.Q := pos_of_mul_pos_right (by nlinarith [sq_nonneg V.R] : 0 < V.P*V.Q) hvp.le
  have hm : (width (-A.R) * width (-V.R))^2 ≤ A.P*A.Q*(V.P*V.Q) := by
    rw [mul_pow,width_sq,width_sq,neg_sq,neg_sq,show 1+A.R^2=A.P*A.Q by linarith]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : 2 * (width (-A.R) * width (-V.R)) ≤ A.Q*V.P + A.P*V.Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [hm,sq_nonneg (A.Q*V.P-A.P*V.Q)]
  unfold loss form normalize axis
  dsimp only
  linarith only [he]

theorem axis_gap (a b : ℝ) :
    (axis a).loss (axis b) = 2*(width a * width b - (1+a*b)) := by
  unfold axis loss form
  dsimp only
  ring

theorem axis_ratio (a b : ℝ) :
    (axis a).loss (axis b) = 2*(a-b)^2/(width a*width b+1+a*b) := by
  have h : (width a*width b)^2 = (1+a*b)^2+(a-b)^2 := by
    rw [mul_pow,width_sq,width_sq]
    ring
  have hh : 0 < width a*width b := mul_pos (width_pos a) (width_pos b)
  by_cases hab : a = b
  · subst b
    rw [axis_gap,← sq,width_sq]
    simp [sq]
  have hp : 0 < width a*width b+1+a*b := by
    by_contra! he
    have hneg : width a*width b ≤ -(1+a*b) := by linarith
    have hf := pow_le_pow_left₀ hh.le hneg 2
    nlinarith only [h,hf,sq_pos_of_ne_zero (sub_ne_zero.mpr hab)]
  rw [axis_gap,eq_div_iff hp.ne']
  linarith only [h]

theorem orbit_iff {ι : Type*} [Fintype ι] {U W : ι → Cov} {w : ι → ℝ} {E : ℝ}
    (hu : ∀ i, (U i).ground) (hw : ∀ i, (W i).ground) (hb : ∀ i, 0 ≤ w i) :
    (∃ V Z : ι → Cov, (∀ i, (V i).phys ∧ (Z i).phys ∧ (V i).R = (Z i).R) ∧
      cost w U V ≤ E ∧ cost w W Z ≤ E) ↔
    (∑ i, w i * (normalize (U i)).price (normalize (W i))) ≤ E := by
  rw [← common_iff (A:=fun i => normalize (U i)) (B:=fun i => normalize (W i)) (fun i => axis_ground (-(U i).R)) (fun i => axis_ground (-(W i).R)) hb]
  constructor
  · rintro ⟨V,Z,hv,h₁,h₂⟩
    refine ⟨fun i => normalize (V i),fun i => (axis_ground _).phys,
      le_trans (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (normalize_le (hu i) (hv i).1) (hb i)) h₁,?_⟩
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hb i)) h₂
    change (normalize (W i)).loss (axis (-(V i).R)) ≤ _
    rw [(hv i).2.2]
    exact normalize_le (hw i) (hv i).2.1
  · rintro ⟨V,hv,h₁,h₂⟩
    have lift (A : ι → Cov) (ha : ∀ i, (A i).ground) :
        ∃ Z : ι → Cov, (∀ i, (Z i).phys ∧ (Z i).R = (V i).R) ∧
        cost w A Z = cost w (fun i => normalize (A i)) V := by
      choose r hr he using fun i => choose_scale (ha i)
      refine ⟨fun i => scale (r i)⁻¹ (V i),fun i => ⟨⟨mul_pos (inv_pos.mpr (hr i)) (hv i).1,?_⟩,
        rfl⟩,sum_congr rfl fun i _ => ?_⟩
      · have h : 1 ≤ (V i).det := (hv i).2
        have hi := hr i
        unfold det scale at *
        dsimp only
        field_simp
        linarith
      · dsimp only
        rw [← he]
        have hi := hr i
        congr 1
        unfold scale loss form
        dsimp only
        field_simp
    obtain ⟨Z,hz,he⟩ := lift U hu
    obtain ⟨Y,hy,hf⟩ := lift W hw
    exact ⟨Z,Y,fun i => ⟨(hz i).1,(hy i).1,(hz i).2.trans (hy i).2.symm⟩,
      he.le.trans h₁,hf.le.trans h₂⟩

end ModularTime.Gowdy.Cov
