import TorusInsideWaveCube
import TorusPacketCharge

/-! # Physical labels of the three standing waves -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Balanced paired SquareSummable)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame)
open LatticeAtlas (envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def label (i j k : Site) (d x y z : ℝ) : Labels :=
  canonical b ρ (point i j k d x y z).1 (point i j k d x y z).2

/-- Exactly two circular signs per selected site, with no homogeneous modes. -/
def circular (i j k : Site) : Finset AllMode :=
  ((sites i j k) ×ˢ (Finset.univ : Finset Bool)).map Function.Embedding.inr

theorem Test.site_card (t : Test u a i j k d) : (sites i j k).card = 3 := by
  simp [sites,t.ij,t.ik,t.jk]

theorem Test.circular_card (t : Test u a i j k d) : (circular i j k).card = 6 := by
  simp [circular,t.site_card]

theorem label_shear (i j k : Site) (d x y z : ℝ) (g : Fin 5) :
    label b ρ i j k d x y z (.inl g) = 0 := by
  obtain ⟨hq,hp⟩ := shear_zero i j k d x y z
  rw [label,canonical_eq]
  apply Complex.ext <;> simp [encode,hq,hp]

theorem label_opposite (hij : i ≠ j) (k : Site) (d x y z : ℝ) (l : Site) :
    label b ρ i j k d x y z (.inr (l,false)) = -label b ρ i j k d x y z (.inr (l,true)) := by
  rw [label,canonical_eq]
  apply Complex.ext <;> simp [encode,qr,Clip.pi,position,momentum hij,neg_div]

theorem paired_zero (hij : i ≠ j) (k : Site) (d x y z : ℝ) (m : I) (l : Site) :
    paired (label b ρ i j k d x y z) m l = 0 := by
  simp [paired,label_opposite b ρ hij]

theorem label_balanced (hij : i ≠ j) (k : Site) (d x y z : ℝ) :
    Balanced (label b ρ i j k d x y z) := by
  intro m
  exact hasSum_zero.congr_fun fun l => paired_zero b ρ hij k d x y z m l

private theorem label_zero_iff (hij : i ≠ j) (k : Site) (d x y z : ℝ) (l : Site) (e : Bool) :
    label b ρ i j k d x y z (.inr (l,e)) = 0 ↔
      (point i j k d x y z).1.2 (idx l 1) = 0 ∧ (point i j k d x y z).2.2 (idx l 1) = 0 := by
  have hq : (point i j k d x y z).1.2 (idx l 0) = 0 := by simp [position]
  have hp : (point i j k d x y z).2.2 (idx l 0) = 0 := by simp [momentum hij]
  rw [label,canonical_eq,Complex.ext_iff]
  cases e <;> simp [encode,qr,Clip.pi,unitFrame,hq,hp,div_eq_zero_iff,
    (envelope_pos (idx l 0)).ne',(b.pos l).ne',and_comm]

private theorem sign_ne {t : ℝ} (h : t^2 = 1) : t ≠ 0 := by
  rintro rfl
  norm_num at h

theorem label_active (t : Test u a i j k d) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1)
    (l : Site) (e : Bool) : label b ρ i j k d x y z (.inr (l,e)) ≠ 0 ↔ l ∈ sites i j k := by
  rw [Ne,label_zero_iff b ρ t.ij,position,momentum t.ij]
  simp only [sites,Finset.mem_insert,Finset.mem_singleton]
  split_ifs <;> simp_all [t.pos.ne',sign_ne hx,sign_ne hy,sign_ne hz]

theorem label_support (t : Test u a i j k d) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    Function.support (label b ρ i j k d x y z) = ↑(circular i j k) := by
  ext m
  rcases m with g|⟨l,e⟩
  · simp [Function.mem_support,label_shear,circular]
  · simp [Function.mem_support,label_active b ρ t hx hy hz,circular]

theorem label_summable (t : Test u a i j k d) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    SquareSummable (label b ρ i j k d x y z) := by
  refine summable_of_ne_finset_zero (s:=circular i j k) fun m hm => ?_
  have h : label b ρ i j k d x y z m = 0 := by
    by_contra hn
    have hs : m ∈ Function.support (label b ρ i j k d x y z) := hn
    rw [label_support b ρ t hx hy hz] at hs
    exact hm hs
  simp [h]

#print axioms Test.circular_card
#print axioms label_shear
#print axioms label_opposite
#print axioms label_balanced
#print axioms label_active
#print axioms label_support
#print axioms label_summable
end ADM.Quantum.TorusAtlas.Clip.InsideWave
