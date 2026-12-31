import SliceHorizonTour

/-! # Sharp cost of two restored paths with or without a displacement bound -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
variable {w v : Word} {n : ℕ} {θ φ R : ℝ}

structure Reversible (w v : Word) (n : ℕ) : Prop where
  left : Loop w
  right : Loop v
  wl : w.length ≤ n
  vl : v.length ≤ n

theorem required (w v : Word) {a B : ℝ} (ha : plus w v a θ = 1)
    (hb : plus w v a φ = 0) (h : |w.area-v.area| ≤ B) : π ≤ B * |θ-φ| := by
  have hg := plus_gap w v a θ φ (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  rw [ha,hb,sub_zero,abs_one] at hg
  exact (visibility_one (mul_nonneg ((abs_nonneg _).trans h) (abs_nonneg _))).mp
    (le_antisymm (Real.sin_le_one _) hg)

theorem Reversible.budget {a : ℝ} (h : Reversible w v n) (ha : plus w v a θ = 1)
    (hb : plus w v a φ = 0) : 8*π ≤ n^2 * |θ-φ| := by
  have he := required w v ha hb (B:=(n:ℝ)^2/8)
    (by linarith only [loop_bound h.left h.right h.wl h.vl])
  linarith only [he]

theorem Closed.box_budget {a : ℝ} (h : Closed w v) (hw : w.confined R) (hv : v.confined R)
    (ha : w.length ≤ n) (hb : v.length ≤ n) (hc : plus w v a θ = 1)
    (hd : plus w v a φ = 0) : π ≤ n*R * |θ-φ| :=
  required w v hc hd (h.confined_bound hw hv ha hb)

theorem match_pi {B : ℝ} (h : π ≤ B * |θ-φ|) (he : (w.area-v.area)*(θ-φ) = min (B*|θ-φ|) π) :
    ∃ a : ℝ, plus w v a θ = 1 ∧ plus w v a φ = 0 := by
  obtain ⟨hp,hq⟩ := centered_law he
  have hs := (visibility_one (Real.pi_pos.le.trans h)).mpr h
  rw [hs] at hp hq
  exact ⟨_,hp.trans (by norm_num),hq.trans (by norm_num)⟩

theorem restore_free (m : ℕ) (h : π ≤ 2*m^2 * |θ-φ|) :
    ∃ w v : Word, ∃ a : ℝ, Reversible w v (4*m) ∧ plus w v a θ = 1 ∧ plus w v a φ = 0 := by
  obtain ⟨r,hr,ht⟩ := tune (by positivity : (0:ℝ) ≤ 2*m^2) θ φ
  obtain ⟨hw,ha,hp⟩ := tour_cost (show |-r| ≤ 1 by rwa [abs_neg]) m
  obtain ⟨hv,hb,hq⟩ := tour_cost hr m
  obtain ⟨a,h₁,h₂⟩ := match_pi (w:=tour m (-r)) (v:=tour m r) h (by
    rw [hp,hq,← ht]; ring)
  exact ⟨_,_,a,⟨hw,hv,ha.le,hb.le⟩,h₁,h₂⟩

theorem restore_confined (m : ℕ) (h : π ≤ 8*m * |θ-φ|) :
    ∃ w v : Word, ∃ a : ℝ, Reversible w v (8*m+4) ∧ w.confined 1 ∧ v.confined 1 ∧
      plus w v a θ = 1 ∧ plus w v a φ = 0 := by
  obtain ⟨r,hr,ht⟩ := tune (by positivity : (0:ℝ) ≤ 8*m) θ φ
  obtain ⟨hw,hs,ha,hp⟩ := echo_cost hr m
  obtain ⟨hv,hk,hb,hq⟩ := echo_cost (show |-r| ≤ 1 by rwa [abs_neg]) m
  obtain ⟨a,h₁,h₂⟩ := match_pi (w:=echo m r) (v:=echo m (-r)) h (by
    rw [hp,hq,← ht]; ring)
  exact ⟨_,_,a,⟨hw,hv,ha.le,hb.le⟩,hs,hk,h₁,h₂⟩
#print axioms required
#print axioms Reversible.budget
#print axioms Closed.box_budget
#print axioms match_pi
#print axioms restore_free
#print axioms restore_confined

end ADM.Slice.GraphFlux.ProperNormal.Horizon
