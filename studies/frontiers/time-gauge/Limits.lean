import Frontiers.time_gauge.extensions.Beam
import Frontiers.time_gauge.extensions.Population

/-! Exact late error for every fixed binary conserving test and every
convergent prediction. Work with an abstract winding hypothesis so that
no special form of the rate of winding is needed. -/
namespace SizeTest
open Complex Filter Topology SizeRead
noncomputable section

structure Winding (f : ℝ → Triple) (b : Triple) : Prop where
  nz : b ≠ 0
  fixed : ∀ i, Tendsto (fun s => pop (f s) i) atTop (𝓝 (pop b i))
  turns : ∃ t : ℝ → ℝ, ContinuousOn t (Set.Ici 1) ∧ Tendsto t atTop atBot ∧
    Tendsto (fun s => rotor (t s) * fringe (f s)) atTop (𝓝 (fringe b))

variable {f : ℝ → Triple} {b : Triple} {E : Test} {δ : ℝ}

theorem winding {k q e : ℝ} {u : Triple} (hk : 0 < k) (he : 0 < e) (q1 : q ≤ 1/3)
    (nz : u 0 ≠ 0) (g : growing k q e u f) : Winding f (remaining k q e u) := by
  have n := survives (k:=k) (q:=q) (e:=e) nz
  have z := corrected hk he g
  have l := rotated n z
  simp_rw [bend_eq] at l
  exact ⟨n,pop_limit n z,_,smooth k q e,Never.tie_grows hk q1 he,l⟩

theorem amplitude (o : Winding f b) :
    Tendsto (fun s => ‖fringe (f s)‖) atTop (𝓝 ‖fringe b‖) := by
  obtain ⟨t,_,_,l⟩ := o.turns
  exact radius (t:=t) (g:=fun s => fringe (f s)) l

def swingSize (E : Test) (b : Triple) := ‖gain E‖ * ‖fringe b‖
def best (b : Triple) := Real.sqrt 2 / 2 * ‖fringe b‖

theorem reaches (o : Winding f b) (h : Allowed E) {r : ℝ} (e : |r| = swingSize E b) :
    visits (fun s => prob E (f s)) (offset E b + r) := by
  obtain ⟨t,c,d,l⟩ := o.turns
  have q : Tendsto (fun s => rotor (t s) * (gain E * fringe (f s))) atTop
      (𝓝 (gain E * fringe b)) :=
    (l.const_mul (gain E)).congr fun s => mul_left_comm _ _ _
  obtain ⟨s,u,v⟩ := circle c d (g:=fun s => gain E * fringe (f s)) q (w:=(r:ℂ))
    (by rw [norm_real,Real.norm_eq_abs,norm_mul]; exact e)
  refine ⟨s,u,?_⟩
  have y := (continuous_re.tendsto _).comp v
  rw [ofReal_re] at y
  simp_rw [separate h]
  exact ((steadies E o.fixed).comp u).add y

def late (x y : ℝ → ℝ) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, |x s - y s| < δ+ε

theorem deviation (h : Allowed E) (a : Triple) (y : ℝ) :
    |prob E a - y| ≤ swingSize E a + |offset E a - y| := by
  rw [separate h,add_comm,add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans_eq (norm_mul _ _)) le_rfl)

theorem exact_error (o : Winding f b) (h : Allowed E) {y : ℝ → ℝ} {d : ℝ}
    (c : Tendsto y atTop (𝓝 d)) :
    late (fun s => prob E (f s)) y δ ↔ swingSize E b + |offset E b - d| ≤ δ := by
  constructor
  · intro ok
    have m : 0 ≤ swingSize E b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    have a := (ok ε hε).mono fun _ l => l.le
    have p := abs_le.mp (comparison (reaches o h (abs_of_nonneg m)) c a)
    have n := abs_le.mp (comparison (reaches o h ((abs_neg _).trans (abs_of_nonneg m))) c a)
    rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith
  · intro bound ε hε
    have w := ((amplitude o).const_mul ‖gain E‖).add ((steadies E o.fixed).sub c).abs
    filter_upwards [w.eventually (gt_mem_nhds (bound.trans_lt (lt_add_of_pos_right _ hε)))]
      with s u
    exact (deviation h _ _).trans_lt u

theorem largest (b : Triple) :
    (∀ E, Allowed E → swingSize E b ≤ best b) ∧
    Allowed (sharpTest 1) ∧ swingSize (sharpTest 1) b = best b ∧ best b ≤ Real.sqrt 2 / 8 := by
  obtain ⟨ok,e,_⟩ := optimal (norm_one (α:=ℂ))
  refine ⟨fun E h => mul_le_mul_of_nonneg_right (gain_le h) (norm_nonneg _),ok,?_,?_⟩
  · rw [swingSize,e,best]
  · unfold best
    have z := mul_le_mul_of_nonneg_left (fringe_le b) (by positivity : 0 ≤ Real.sqrt 2/2)
    linarith

end
end SizeTest
