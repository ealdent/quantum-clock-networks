import ModularTime.AreaPowerLine
import ModularTime.AreaBinary

/-! The mean-cost experiment for positions has exactly the original
deterministic diameter risk, with an arbitrary common gain and a
different allowed log interval at each harmonic. Center each log
interval by a known translation of the negative log power. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Cov Finset Real Set
set_option maxHeartbeats 1150000

structure Position {I : Type*} (H : ℝ) (h : I → ℝ) where
  θ : ℝ
  gain : ℝ
  err : I → ℝ
  band : θ ∈ Icc (0:ℝ) H
  allow : ∀ i, |err i| ≤ h i/2

variable {I : Type*} {H E r b : ℝ} {w u h : I → ℝ}

def center (u : I → ℝ) (s : Position H h) (i : I) :=
  logRate (u i) s.θ - s.gain - s.err i

variable [Fintype I]

theorem pair_bound (hw : ∀ i, 0 ≤ w i)
    (hb : Majorant (charge w u h : Chord H → ℝ) half E r b)
    (s p : Position H h) (hs : p.θ ≤ s.θ) :
    ((s.θ-p.θ)/2)^2 ≤ r + b*(omega w (center u s) (center u p)-E) := by
  let q : Chord H := ⟨p.θ,s.θ-p.θ,s.gain-p.gain,p.band.1,sub_nonneg.mpr hs,
    by linarith only [s.band.2]⟩
  refine (hb.2.2 q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hb.1))
  unfold charge bill omega
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have he : |s.err i-p.err i| ≤ h i := (abs_sub _ _).trans
    (by linarith only [s.allow i,p.allow i])
  have hid : center u s i-center u p i = drift u q.x q.d i-q.c-(s.err i-p.err i) := by
    simp only [q,center,drift,add_sub_cancel]
    ring
  rw [hid,rootGap_sq]
  exact adjust_lower he

theorem realize (hh : ∀ i, 0 ≤ h i) (w u : I → ℝ) (q : Chord H) :
    ∃ s p : Position H h, s.θ-p.θ = q.d ∧
      omega w (center u s) (center u p) = charge w u h q := by
  choose z ha hz using fun i => adjust (drift u q.x q.d i-q.c) (hh i)
  let s : Position H h := ⟨q.x+q.d,q.c,fun i => z i/2,⟨add_nonneg q.hx q.hd,q.hi⟩,fun i => by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (ha i) (by norm_num)⟩
  let p : Position H h := ⟨q.x,0,fun i => -(z i/2),⟨q.hx,by linarith only [q.hi,q.hd]⟩,fun i => by
    rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (ha i) (by norm_num)⟩
  refine ⟨s,p,show q.x+q.d-q.x=q.d by ring,?_⟩
  unfold omega charge bill
  apply sum_congr rfl
  intro i _
  have he : center u s i-center u p i=drift u q.x q.d i-q.c-z i := by
    unfold center drift s p
    dsimp only
    ring
  rw [he,← sq_abs (rootGap _),abs_gap,hz,rootGap_sq]
  rfl

theorem power_exact [Nonempty I] (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 < u i)
    (hh : ∀ i, 0 ≤ h i) (hH : 0 ≤ H) (hE : 0 < E) (hr : 0 ≤ r) :
    succeeds w (center (H:=H) (h:=h) u) (fun s => s.θ) E r ↔
      ∀ q : Chord H, q.x = H-q.d → charge w u h q ≤ E → half q ≤ r := by
  constructor
  · intro hs q _ hc
    obtain ⟨s,p,he,hq⟩ := realize hh w u q
    have ht := share_lower hs s p (by simp : (1:ℝ) ∈ Icc (0:ℝ) 1)
      (by rw [one_mul,hq]; exact hc)
    rw [one_mul,he] at ht
    exact ht
  intro hbound
  obtain ⟨a,ha⟩ := power_line hw hu hh hH hE hr hbound
  have hm : widthTest (fun s : Position H h => s.θ)
      (fun s => observation w (center u s)) E r (fun _ => a) := by
    apply support hw _ _ ha.1 ha.2.1
    intro s p
    rcases le_total p.θ s.θ with hs|hs
    · exact pair_bound hw ha s p hs
    · rw [omega_comm,← neg_sub p.θ s.θ,neg_div,neg_sq]
      exact pair_bound hw ha p s hs
  exact ⟨_,fun p => (hm.bounds (fun s => cost_nonneg hw (center u s)) p).two⟩

end ModularTime.Gowdy.Shared
