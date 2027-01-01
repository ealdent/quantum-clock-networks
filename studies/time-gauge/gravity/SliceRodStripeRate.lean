import SliceRodStripeBase

/-! # The rod contrast has a nonzero signed launch derivative on the full Hamiltonian curve -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Motion.Moving (Segment)
open Stripe (data factor mass)
variable {us : Atlas s (-4*H)}

theorem wave_flip (p : ℝ) :
    translate halfTurn (Stripe.wave p) = -Stripe.wave p := by
  apply eval_ext
  intro x
  simp [halfTurn,axis,eval_translate,Real.cos_add_pi]

theorem gap_wave (p : ℝ) : gap (Stripe.wave p) = (2:ℝ) • Stripe.wave p := by
  rw [gap,wave_flip,sub_neg_eq_add,← two_smul ℝ]

theorem launch_X (s H p : ℝ) : pos (data s H p) = 0 := by
  simp [pos,data,diagDiff]

theorem launch_K (s H p : ℝ) :
    mom (data s H p) = (2*H*exp (3*s)) • Stripe.wave p := by
  rw [mom,data,diagDiff]
  dsimp only
  rw [Stripe.seed,map_smul,map_smul,map_add,map_smul,map_smul,Stripe.frame_mode,
    Stripe.frame_axis,show 3*s = 2*s+s by ring,Real.exp_add]
  apply eval_ext
  intro x
  simp [Stripe.block,map_smul]
  ring

theorem cross_zero (s H p : ℝ) : cross (data s H p) = 0 := by
  have e : translate halfTurn 0 = 0 := by
    apply eval_ext
    intro x
    rw [eval_translate,map_zero,map_zero]
  rw [cross,launch_X,gap,e,sub_zero,mul_zero,map_zero]

theorem slope_line {v : TorusAtlas.State} (hv : pos v = (4 * factor p) • Stripe.wave p) :
    HasDerivAt (fun t : ℝ => cross (data s H p + t • v))
      (16 * H * exp (3*s) * factor p * mass p) 0 := by
  let y := data s H p
  have hq (t : ℝ) : pos (y + t • v) = t • pos v := by
    simp [y,pos,data,diagDiff,smul_sub]
  have hk (t : ℝ) : mom (y + t • v) = mom y + t • mom v := by
    simp only [mom,Prod.snd_add,Prod.smul_snd,map_add,map_smul,diagDiff,
      Pi.add_apply,Pi.smul_apply,smul_sub]
    abel
  have he (t : ℝ) : cross (y + t • v) = t * (avg (mom y * gap (pos v)) + t * cross v) := by
    rw [cross,hq,hk,gap,translate_smul,← smul_sub,add_mul,mul_smul_comm,
      mul_smul_comm,smul_mul_assoc,map_add,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul,cross,gap]
    ring
  have h0 : avg (mom y * gap (pos v)) = 16 * H * exp (3*s) * factor p * mass p := by
    rw [hv,gap,translate_smul,← smul_sub]
    change avg (mom (data s H p) * ((4*factor p) • gap (Stripe.wave p))) = _
    rw [launch_K,gap_wave,smul_mul_assoc,mul_smul_comm,mul_smul_comm,← pow_two,
      map_smul,map_smul,map_smul,Stripe.wave_mass]
    simp only [smul_eq_mul]
    ring
  have hm := (hasDerivAt_id' (0:ℝ)).mul
    (((hasDerivAt_id' (0:ℝ)).mul_const (cross v)).const_add (avg (mom y * gap (pos v))))
  have hh : (fun t : ℝ => cross (data s H p + t • v)) =
      (fun t : ℝ => t) * (fun t : ℝ => avg (mom y * gap (pos v)) + t * cross v) := funext he
  rw [hh]
  simpa only [h0,zero_mul,one_mul,add_zero] using hm

theorem launch_rate (q : Segment us a T ε γ) (hi : γ 0 = data s H p)
    (hp : Stripe.SmallWave p) :
    HasDerivAt (fun t => cross (γ t)) (16 * H * exp (3*s) * factor p * mass p) 0 := by
  obtain ⟨hd,v,hv,hr⟩ := q.solution 0 (q.in_time q.zero)
  rw [hi] at hd hr
  obtain ⟨b⟩ := TorusAtlas.gauge_exists us
  have he : frame v.2.1 = frame (Stripe.rate p) := by
    refine Project.matches_unique (frame_free _) (frame_free _) hr.position ?_
    exact Project.matches_of_all fun x => by rw [← Stripe.speed hd hp b,b.velocity hd]
  have hv' : pos v = (4 * factor p) • Stripe.wave p := by
    rw [pos,he]
    exact Stripe.rate_wave p
  have h := (cross_smooth hd).differentiableAt (by norm_num)
  have hm : HasDerivAt (fun t : ℝ => data s H p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (data s H p)
  have hline := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hm (by simp)
  have htr := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hi.symm
  rw [← hline.unique (slope_line hv')]
  exact htr

#print axioms launch_K
#print axioms slope_line
#print axioms launch_rate
end ADM.Slice.Rod.StripeClock
