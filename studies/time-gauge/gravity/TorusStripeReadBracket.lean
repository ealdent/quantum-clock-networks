import TorusStripeReadModes
import TorusStripeReadDetector
import TorusOrbitBoundInterior

/-! # The full clipped Hamiltonian acts on the geometric detector at launch -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)

open Clip (slots rawQ rawP)
open AntiWick.Infinite.Packet.Chart (rawQ_canonical rawP_canonical)

theorem unclip_shear (ha : 0 < a) {q : Coord} (hq : ‖q‖ ≤ a/4) (j : Fin 5) :
    clipSingle a (slots q) j = shearUnit j := by
  apply clipSingle_near ha hq
  rw [Clip.small_identity ha hq,sub_self,abs_zero]
  positivity

theorem unclip_wave (ha : 0 < a) {q : Coord} (hq : ‖q‖ ≤ a/4) (i : Site) (k : Fin 2) :
    waveVector a (slots q) i k = TorusAtlas.wave i k := by
  apply waveVector_near ha hq
  intro j
  rw [Clip.small_identity ha hq,sub_self,abs_zero]
  positivity

theorem finite_action {q y : Coord} (ha : 0 < a) (hq : ‖q‖ ≤ a/4) (hy : ‖y‖ ≤ a/4)
    (u : Atlas s (-4*H)) (d : State) (L : Differential) (S : Finset Site) :
    finiteDar a (slots q) (slots y) L (clockJet u d) S =
      L (0,select S (u.velocity d),select S (u.force d)) := by
  let Q := L.comp TorusAtlas.X
  let P := L.comp TorusAtlas.P
  have he (v : Coord) : dar L (clockJet u d) v v = u.velocity d v * Q v + u.force d v * P v := by
    rw [dar,clockJet,Atlas.velocity,Atlas.force]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    change L (0,v,0) * _ - L (0,0,v) * _ = _ * L (0,v,0) + _ * L (0,0,v)
    ring
  have h (v z : Coord) : L (0,v,z) = Q v + P z := by
    rw [show ((0,v,z) : State) = (0,v,0) + (0,0,z) by simp,map_add]
    rfl
  rw [h,finiteDar]
  simp only [shearDar,waveDar,unclip_shear ha hq,unclip_shear ha hy,
    unclip_wave ha hq,unclip_wave ha hy,he,select,map_add,map_smul,map_sum,
    smul_eq_mul,Finset.sum_add_distrib]
  ring

theorem energy_variation (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
    (v : Coord) : energyJet (innerClock u) (weaken (data s H p)) (0,rate p,v) =
      calibration s H p := by
  let e : State := (0,rate p,v)
  let y := data s H p
  have hm : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add y
  have h := (inner_smooth hd.relaxed).differentiableAt (by norm_num)
  have hh : HasFDerivAt (fun z => innerClock u (weaken z))
      (energyJet (innerClock u) (weaken y)) (y + (0:ℝ) • e) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt.comp y weaken.hasFDerivAt
  have hz := hh.comp_hasDerivAt (0:ℝ) hm
  simp only [Function.comp_def,inner_eq] at hz
  exact hz.unique (line_variation hd hp v)

/-- The initial displacement, independent of the semiclassical unit. -/
def center (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ) :=
  canonical β ρ (data s H p).2.1 (data s H p).2.2

def Fits (a s H p : ℝ) : Prop := ‖(data s H p).2.2‖ ≤ a/4

theorem Fits.zero (h : Fits a s H p) : ‖(data s H p).2.1‖ ≤ a/4 := by
  change ‖(0:Coord)‖ ≤ a/4
  rw [norm_zero]
  exact (norm_nonneg _).trans h

theorem Fits.launch (h : Fits a s H p) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) : decode β ρ w (center β ρ s H p) = data s H p :=
  recover β ρ w h.zero h

theorem Fits.inside (h : Fits a s H p) (w : Window u a) : Ball s u.t (data s H p) := by
  apply w.inside
  rw [Clip.domain_iff]
  exact ⟨by change |s-s| ≤ a; simpa using w.pos.le,
    (max_le_iff.mp ((show max ‖(data s H p).2.1.1‖ ‖(data s H p).2.1.2‖ ≤ a/4 from h.zero).trans (by linarith [w.pos]))),
    (max_le_iff.mp ((show max ‖(data s H p).2.2.1‖ ‖(data s H p).2.2.2‖ ≤ a/4 from h).trans (by linarith [w.pos])))⟩

theorem fits_near (w : Window u a) : ∀ᶠ p in 𝓝 (0:ℝ), Fits a s H p := by
  have hh := (data_continuous s H).snd.snd.norm.continuousAt (x:=0)
  have h : ‖(data s H 0).2.2‖ < a/4 := by rw [data_zero]; simp [w.pos]
  exact (hh.eventually (gt_mem_nhds h)).mono fun _ h => le_of_lt h

theorem initial_rate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : Fits a s H p) (hp : SmallWave p) (hS : stripeSites ⊆ S) :
    cylinderRate β ρ w 0 (center β ρ s H p) (innerClock u ∘ stage β ρ w S 0) =
      calibration s H p := by
  have hh : rawState β ρ w 0 (center β ρ s H p) = data s H p := by
    rw [rawState,add_zero]
    exact h.launch β ρ w
  rw [physical_cylinder β ρ w (by simpa using w.pos.le) (inner_compact w),
    hh,retain_data hS,center,rawQ_canonical,rawP_canonical,
    finite_action w.pos h.zero h,selected_speed (h.inside w) hp hS,
    energy_variation (h.inside w) hp]

#print axioms finite_action
#print axioms energy_variation
#print axioms initial_rate

end ADM.Quantum.TorusAtlas.Stripe
