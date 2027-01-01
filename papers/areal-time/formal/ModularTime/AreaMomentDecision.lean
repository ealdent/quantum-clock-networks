import ModularTime.AreaMomentPair
import ModularTime.AreaEnvelope
import ModularTime.AreaWindowDecision

/-! Exact minimax squared error under a single moment constraint.
The upper certificate applies to arbitrary laws on the unit interval.
For necessity, two observations per endpoint suffice. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 1800000
variable {a z E : ℝ}

abbrev Signal := ↥(Icc (0:ℝ) 1)
def value (x : Signal) := x.val
def cost (a : ℝ) (x y : Signal) := |value x-value y| ^ (1+a)
def loss (f : Signal → ℝ) (x y : Signal) := (f y-value x)^2

theorem unit_abs (x y : Signal) : |value x-value y| ∈ Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
  unfold value
  constructor <;> linarith only [x.2.1,x.2.2,y.2.1,y.2.2]

theorem all_responses (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    ∃ f : Signal → ℝ, ∀ x,
      Shared.Majorant (cost a x) (loss f x) (load a z) (risk a z) (slope a z) := by
  have hl := slope_pos ha.1 hz
  have he := supporting_cost ha.1 hz
  have h : Shared.widthTest value (cost a) (load a z) (risk a z) (fun _ => slope a z) := by
    constructor
    · exact fun _ => ⟨hl.le,by linarith only [he,offset_nonneg ha hz]⟩
    intro x y u
    have hm (t : Signal) :
        Shared.radius (cost a) (load a z) (risk a z) (fun _ => slope a z) t u =
        radius a (offset a (slope a z) z) (slope a z) |value t-value u| := by
      unfold Shared.radius radius cost
      congr 1
      linarith only [he]
    rw [hm,hm]
    apply width ha hz (unit_abs x u) (unit_abs y u).1 (unit_abs x y).2
    rw [abs_sub_comm (value y) (value u)]
    exact abs_sub_le _ _ _
  exact ⟨_,h.bounds (fun _ _ => rpow_nonneg (abs_nonneg _) _)⟩

def leftEnd : Signal := ⟨0,le_rfl,zero_le_one⟩
def rightEnd : Signal := ⟨1,zero_le_one,le_rfl⟩

theorem two_endpoints (ha : a ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) (1/2))
    {r : ℝ} {f : Signal → ℝ} (h : ∀ x, Shared.Two (cost a x) (loss f x) (load a z) r) :
    risk a z ≤ r := by
  have hl := (sides hz).1
  have h1 := hz.1
  let u : Signal := ⟨z,h1.le,by linarith only [hz.2]⟩
  let v : Signal := ⟨1-z,hl.le,sub_le_self _ h1.le⟩
  have hp := prob_range ha.1 hz
  have hw : prob a z ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith only [hp.2]⟩
  have hu : (1-prob a z)*cost a leftEnd u+prob a z*cost a leftEnd v ≤ load a z := by
    simp only [cost,leftEnd,u,v,value,zero_sub,abs_neg,abs_of_pos h1,abs_of_pos hl,load,le_refl]
  have hv : (1-prob a z)*cost a rightEnd v+prob a z*cost a rightEnd u ≤ load a z := by
    simp only [cost,rightEnd,u,v,value,sub_sub_cancel,abs_of_pos h1,abs_of_pos hl,load,le_refl]
  have h2 := h leftEnd u v _ hw hu
  have h3 := h rightEnd v u _ hw hv
  change (1-prob a z)*(f u-0)^2+prob a z*(f v-0)^2 ≤ r at h2
  change (1-prob a z)*(f v-1)^2+prob a z*(f u-1)^2 ≤ r at h3
  rw [risk]
  linarith only [h2,h3,Window.overlap_lower (prob a z) (f u),
    Window.overlap_lower (prob a z) (1-f v)]

theorem minimax (ha : a ∈ Ioc (0:ℝ) 1) (he : E ∈ Ioo (0:ℝ) ((1/2:ℝ)^(1+a))) :
    ∃ z ∈ Ioo (0:ℝ) (1/2), load a z = E ∧
      (∃ f : Signal → ℝ, ∀ x, Shared.Majorant (cost a x) (loss f x) E (risk a z) (slope a z)) ∧
      (∀ f : Signal → ℝ, ∀ r, (∀ x, Shared.Two (cost a x) (loss f x) E r) → risk a z ≤ r) := by
  obtain ⟨z,hz,rfl⟩ := signal_exists ha.1 he
  exact ⟨z,hz,rfl,all_responses ha hz,fun _ _ h => two_endpoints ha hz h⟩

theorem midpoint (he : (1/2:ℝ)^(1+a) ≤ E) :
    (∃ f : Signal → ℝ, ∀ x y, loss f x y ≤ 1/4) ∧
    (∀ f : Signal → ℝ, ∀ r, (∀ x, Shared.Two (cost a x) (loss f x) E r) → 1/4 ≤ r) := by
  refine ⟨⟨fun _ => 1/2,?_⟩,?_⟩
  · intro x _
    unfold loss value
    linarith only [mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)]
  intro f r hr
  let v : Signal := ⟨1/2,by norm_num,by norm_num⟩
  have h (x : Signal) (hx : cost a x v ≤ E) : (f v-value x)^2 ≤ r := by
    simpa [loss] using hr x v v 0 ⟨le_rfl,zero_le_one⟩ (by simpa using hx)
  have h1 := h leftEnd (by simpa [cost,value,leftEnd,v] using he)
  have h2 := h rightEnd (by
    simpa only [cost,value,rightEnd,v,show (1:ℝ)-1/2 = 1/2 by norm_num,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)] using he)
  change (f v-0)^2 ≤ r at h1
  change (f v-1)^2 ≤ r at h2
  linarith only [h1,h2,sq_nonneg (f v-1/2)]

end ModularTime.Gowdy.Moment
