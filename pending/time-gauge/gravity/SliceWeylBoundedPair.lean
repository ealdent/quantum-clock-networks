import SliceWeylBoundedShift

/-! # Tidal commutator tests below the particle cutoff -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bounded
open Filter Set
open WaveSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {N n : ℕ} {a b : Mode → ℂ} {x : Core}

open Smear (Profile)
open LocalAction.Torus (chord)
variable {δ ε : ℝ}

def meterBound (N : ℕ) (p : Profile δ) (u : Slot) : ℝ :=
  Real.sqrt ((∑' k, ‖packet p u 0 0 k‖^2) * (4*(N:ℝ)+2))

theorem meter_uniform (N : ℕ) (p : Profile δ) (u : Slot) (r : ℝ) (y : X) :
    ‖meter N p u r y‖ ≤ meterBound N p u := by
  simpa only [meterBound,norm_packet] using meter_norm N p u r y

theorem meter_pair (p : Profile δ) (q : Profile ε) (u v : Slot)
    (r t : ℝ) (y z : X) (hx : Below n x) (hn : n+2 ≤ N) :
    (meter N p u r y * meter N q v t z) (embed x) =
      embed ((read p u r y * read q v t z) x) :=
  B_pair (packet_sum p u r y) (packet_zero p u r y)
    (packet_sum q v t z) (packet_zero q v t z) hx hn

theorem meter_comm (p : Profile δ) (q : Profile ε) (u v : Slot)
    (r t : ℝ) (y z : X) (hx : Below n x) (hn : n+2 ≤ N) :
    (meter N p u r y * meter N q v t z - meter N q v t z * meter N p u r y) (embed x) =
      (∑' k, kernel (p.combine q) u v (t-r) (y-z) k) • embed x := by
  have he : (meter N p u r y * meter N q v t z -
      meter N q v t z * meter N p u r y) (embed x) =
      embed ((read p u r y * read q v t z - read q v t z * read p u r y) x) :=
    B_comm (packet_sum p u r y) (packet_zero p u r y)
      (packet_sum q v t z) (packet_zero q v t z) hx hn
  rw [he,read_ccr,LinearMap.smul_apply,Module.End.one_apply,map_smul]

/-- The two bounded launch operators need no update at the later readings. -/
theorem meter_shift_comm (p : Profile δ) (q : Profile ε) (u v : Slot)
    (r₀ t₀ r t : ℝ) (y z : X) (hx : Below n x) (hn : n+2 ≤ N) :
    let L := flow (-r) * meter N p u r₀ y * flow r
    let R := flow (-t) * meter N q v t₀ z * flow t
    (L*R - R*L) (embed x) =
      (∑' k, kernel (p.combine q) u v ((t₀+t)-(r₀+r)) (y-z) k) • embed x := by
  dsimp only
  rw [meter_shift,meter_shift,meter_comm p q u v _ _ y z hx hn]

theorem meter_spacelike (p : Profile δ) (q : Profile ε) (u v : Slot)
    {r t : ℝ} {y z : X} (hs : δ + ε + |t-r| / 2 < chord y z)
    (hx : Below n x) (hn : n+2 ≤ N) :
    (meter N p u r y * meter N q v t z) (embed x) =
      (meter N q v t z * meter N p u r y) (embed x) := by
  rw [meter_pair p q u v r t y z hx hn,meter_pair q p v u t r z y hx hn,
    (read_commute p q u v hs).eq]

/-- At all sufficiently close distinct readings the commutator is detected
on *every* nonzero state in the allowed sector, in particular the vacuum. -/
theorem meter_near (p : Profile δ) (q : Profile ε) (u : Slot) (r : ℝ) (y : X) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ {N n : ℕ} {x : Core}, Below n x → n+2 ≤ N → x ≠ 0 →
    (meter N p u r y * meter N q u t y) (embed x) ≠
      (meter N q u t y * meter N p u r y) (embed x) := by
  have ht : Tendsto (fun t : ℝ => t-r) (𝓝[≠] r) (𝓝[≠] 0) := by
    simpa only [sub_self] using ((hasDerivAt_id' r).sub_const r).tendsto_nhdsNE one_ne_zero
  filter_upwards [ht.eventually (kernel_near (p.combine q) u)] with t hk N n x hx hn hne
  rw [← sub_ne_zero,← ContinuousLinearMap.sub_apply,meter_comm p q u u r t y y hx hn,
    sub_self]
  exact smul_ne_zero hk (fun h => hne (embed.injective (h.trans (map_zero embed).symm)))

theorem meter_noncommute (p : Profile δ) (q : Profile ε) (u : Slot) (r : ℝ) (y : X) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ N : ℕ, 2 ≤ N →
      ¬Commute (meter N p u r y) (meter N q u t y) := by
  have hg : ground ≠ 0 := by
    intro h
    have e := ground_norm
    rw [h,map_zero,norm_zero] at e
    exact zero_ne_one e
  filter_upwards [meter_near p q u r y] with t ht N hN hc
  exact ht ground_below hN hg (DFunLike.congr_fun hc.eq _)

#print axioms meter_uniform
#print axioms meter_pair
#print axioms meter_comm
#print axioms meter_shift_comm
#print axioms meter_spacelike
#print axioms meter_near
#print axioms meter_noncommute
end ADM.Slice.Tidal.Fock.Bounded
