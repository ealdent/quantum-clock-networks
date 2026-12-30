import ModularTime.LatePeaks

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


open scoped Classical

def shifts (a : ℝ) (u : SeqR) (j : ℕ) : ℝ :=
  if h : Ball u (1/32) then Classical.choose (peak_exists a h j) else 0

def update (a : ℝ) (u : SeqR) (j : ℕ) := -gain a u j (shifts a u j)

variable {u v : SeqR} {a d : ℝ}
theorem shifts_peak (a : ℝ) (h : Ball u (1/32)) (j : ℕ) :
    Peak a u j (shifts a u j) := by
  rw [shifts,dif_pos h]
  exact Classical.choose_spec (peak_exists a h j)

theorem Small.inside (p : Small a) (h : Ball u (1/32)) :
    Ball (update a u) (1/32) := by
  intro j
  rw [update,abs_neg]
  exact (shifts_peak _ h j).budget p h

theorem Small.lip (p : Small a) (h : Ball u (1/32)) (f : Ball v (1/32))
    (z : Ball (u-v) d) : Ball (update a u-update a v) ((1/2)*d) := by
  intro j
  have m := shifts_peak a h j
  have n := shifts_peak a f j
  have b := abs_le.mp (p.gain_diff h f z (m.close p h))
  have c := abs_le.mp (p.gain_diff h f z (n.close p f))
  rw [Pi.sub_apply,update,update]
  exact abs_le.mpr ⟨by linarith [n.2 _ m.1],by linarith [m.2 _ n.1]⟩

def play (a : ℝ) (u : SeqR) (t : ℝ) := ratio a u * cos t + V u t

theorem covering {t : ℝ} (ht : π ≤ t) :
    ∃ j, |t-freq j| ≤ π := by
  let j := ⌊(t-π)/(2*π)⌋₊
  have l : (j:ℝ) ≤ (t-π)/(2*π) :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) (by positivity))
  have g : (t-π)/(2*π) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_lt_iff₀ (by positivity)] at g
  refine ⟨j,?_⟩
  rw [freq,idx,Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Small.hits (p : Small a) {u : SeqR} : play a u a = ratio a u := by
  have h := p.hole.ne'
  unfold play ratio
  field_simp
  ring

theorem offset (h : Ball u (1/32)) (j : ℕ) (d : ℝ) :
    play a u (freq j+d) = ratio a u + (u j + gain a u j d) := by
  rw [play,gain,cos_add,freq_cos,freq_sin,V_freq h.sum]
  ring

structure Balanced (a : ℝ) (u : SeqR) (z : SeqR) : Prop where
  radius : Ball u (1/32)
  close : ∀ j, |z j| ≤ (1/32)/idx j
  peaks : ∀ j, play a u (freq j+z j) = ratio a u
  every : ∀ t, a ≤ t → play a u t ≤ ratio a u

theorem Small.balance (p : Small a) : ∃ u z, Balanced a u z := by
  obtain ⟨u,h,e⟩ := fixed (show (0:ℝ) ≤ 1/32 by norm_num) (update a)
    (fun _ x => p.inside x) (fun _ _ x y _ g => p.lip x y g)
  have up (j : ℕ) : u j = -gain a u j (shifts a u j) := congrFun e.symm j
  refine ⟨u,shifts a u,h,fun j => (shifts_peak _ h j).close p h,?_,?_⟩
  · intro j
    rw [offset h,up]
    ring
  intro t ht
  rcases le_total π t with g|g
  · obtain ⟨j,d⟩ := covering g
    have m := (shifts_peak a h j).2 _ d
    have k := offset (a := a) h j (t-freq j)
    rw [add_sub_cancel] at k
    rw [k,up]
    linarith
  have z := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi p.pos.le g ht)
    (show 0 ≤ ratio a u by linarith [p.ratio_min h])
  exact (add_le_add z (V_step h p.pos.le ht g)).trans p.hits.le

end ModularTime.Alarm

