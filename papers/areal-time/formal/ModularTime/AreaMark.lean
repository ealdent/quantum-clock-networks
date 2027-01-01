import ModularTime.AreaMatrixRisk

/-! A single budget averaged over the hidden clock mark. The worst
mean squared error reduces to a mixture of two pairs, provided
each pair has an equal-cost observation and the common slope test holds. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Cov
set_option maxHeartbeats 900000

variable {T X I : Type*} [Fintype I] {w : I → ℝ} {E r : ℝ}

def gap (v : T → ℝ) (z : T × T) := ((v z.1 - v z.2)/2)^2

def averaged (v : T → ℝ) (c : T → X → ℝ) (E r : ℝ) : Prop :=
  ∃ g : X → ℝ, Two (fun z : T × X => c z.1 z.2)
    (fun z => (g z.2 - v z.1)^2) E r

theorem half_sum (a b x : ℝ) :
    ((a-b)/2)^2 ≤ ((x-a)^2+(x-b)^2)/2 := by
  linarith only [sq_nonneg (x-(a+b)/2)]

/-- Single-budget duality. One and the same slope must work for
all marks. No compactness or finite parameter set is needed. -/
theorem averaged_iff (v : T → ℝ) (c : T → X → ℝ) (P : T × T → ℝ)
    (hE : 0 < E) (hz : ∃ z, P z = 0) (hc : ∀ t x, 0 ≤ c t x)
    (hm : ∀ s t, ∃ x, c s x = P (s,t) ∧ c t x = P (s,t))
    (hs : ∀ b, Majorant P (gap v) E r b → widthTest v c E r (fun _ => b)) :
    averaged v c E r ↔ Two P (gap v) E r := by
  obtain ⟨⟨s,t⟩,h0⟩ := hz
  obtain ⟨x,hx,_⟩ := hm s t
  have hz' : ∃ z : T × X, c z.1 z.2 = 0 := ⟨(s,x),hx.trans h0⟩
  rw [two_iff (loss:=gap v) hE (fun _ => sq_nonneg _) ⟨(s,t),h0⟩]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨b,hb⟩ := (two_iff hE (fun z => sq_nonneg (g z.2-v z.1)) hz').mp hg
    refine ⟨b,hb.1,hb.2.1,?_⟩
    rintro ⟨i,j⟩
    obtain ⟨y,hi,hj⟩ := hm i j
    have ha : (g y-v i)^2 ≤ r+b*(c i y-E) := hb.2.2 (i,y)
    have hd : (g y-v j)^2 ≤ r+b*(c j y-E) := hb.2.2 (j,y)
    rw [hi] at ha
    rw [hj] at hd
    exact (half_sum (v i) (v j) (g y)).trans (by linarith only [ha,hd])
  · rintro ⟨b,hb⟩
    have h := hs b hb
    refine ⟨rule v c E r (fun _ => b),Majorant.two (a:=b) ?_⟩
    exact ⟨hb.1,hb.2.1,fun z => (h.bounds hc z.1).2.2 z.2⟩

theorem averaged_scalar [Nonempty T] (hw : ∀ i, 0 ≤ w i) (hE : 0 < E)
    (v : T → ℝ) (u : T → I → ℝ) :
    averaged v (fun t => observation w (u t)) E r ↔
      Two (fun z : T × T => omega w (u z.1) (u z.2)) (gap v) E r := by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine averaged_iff v _ _ hE ⟨(t,t),?_⟩ (fun _ => cost_nonneg hw _) ?_ ?_
  · simp [omega,rootGap]
  · exact fun s t => ⟨_,cost_midpoint w (u s) (u t)⟩
  · exact fun b h => support hw v u h.1 h.2.1 (fun s t => h.2.2 (s,t))

theorem matrix_midpoint (w : I → ℝ) (u v : I → Ground) :
    ∃ x, matrixCost w u x = matrixPrice w u v ∧ matrixCost w v x = matrixPrice w u v := by
  let x : I → Ground := fun i =>
    ⟨_,middle_ground (u i).property (v i).property⟩
  have h (i : I) := Cov.shared (u i).property (v i).property
  refine ⟨x, sum_congr rfl (fun i _ => ?_),sum_congr rfl (fun i _ => ?_)⟩
  · exact congrArg (w i * ·) (h i).1
  · exact congrArg (w i * ·) (h i).2

theorem averaged_matrix [Nonempty T] (hw : ∀ i, 0 ≤ w i) (hE : 0 < E)
    (v : T → ℝ) (u : T → I → Ground) :
    averaged v (fun t => matrixCost w (u t)) E r ↔
      Two (fun z : T × T => matrixPrice w (u z.1) (u z.2)) (gap v) E r := by
  obtain ⟨t⟩ := ‹Nonempty T›
  refine averaged_iff v _ _ hE ⟨(t,t),?_⟩ ?_
    (fun s t => matrix_midpoint w (u s) (u t)) ?_
  · have h (i : I) : (u t i).val.price (u t i).val = 0 := by
      rw [price,loss,Cov.self (u t i).property]
      norm_num
      exact sub_eq_zero.mpr ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num))
    simp [matrixPrice,h]
  · exact fun t x => sum_nonneg (fun i _ =>
      mul_nonneg (hw i) (Cov.nonneg (u t i).property (x i).property.phys))
  · exact fun b h => matrix_support hw v u h.1 h.2.1 (fun s t => h.2.2 (s,t))

end ModularTime.Gowdy.Shared
