import TorusPacketFixed
import TorusClipEncode
import TorusAtlasCharge

/-! # Exact charge on the Einstein chart and canonical semiclassical labels -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Chart
open TorusAtlas (Coord Atlas Ball)
open TorusAtlas.Clip
open LatticeCharge (idx angular)
open LatticeAtlas (coefficient)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

/-- Keep physical canonical data and all widths fixed. The reference frame's
unit cancels the unit used by Clip.encode. -/
def canonical (x p : Coord) : Packet.Labels := b.unit • encode b ρ x p

def unitFrame : ScaleTT.Frame := ⟨b.width,b.pos,1,zero_lt_one⟩

theorem canonical_eq (x p : Coord) :
    canonical b ρ x p = encode (unitFrame b) ρ x p := by
  have hu := b.positive
  have hr := ρ.property
  have h2 : 0 < Real.sqrt 2 := by positivity
  funext j
  rcases j with g|⟨i,(_|_)⟩
  · apply Complex.ext <;> simp only [canonical,Pi.smul_apply,encode,unitFrame,
      Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> field_simp
  · have hw := b.pos i
    apply Complex.ext <;> simp only [canonical,Pi.smul_apply,encode,unitFrame,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,qr,TorusAtlas.Clip.pi] <;>
      field_simp
  · have hw := b.pos i
    apply Complex.ext <;> simp only [canonical,Pi.smul_apply,encode,unitFrame,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,qr,TorusAtlas.Clip.pi] <;>
      field_simp

theorem rawQ_scale (m : ℝ) (z : Packet.Labels) :
    rawQ b ρ 1 (m • z) = rawQ b ρ m z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [rawQ,Pi.smul_apply,Complex.smul_re,smul_eq_mul]; ring
  simp only [rawQ,Pi.smul_apply,sumLabel,diffLabel,← smul_add,← smul_sub,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  split <;> ring

theorem rawP_scale (m : ℝ) (z : Packet.Labels) :
    rawP b ρ 1 (m • z) = rawP b ρ m z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [rawP,Pi.smul_apply,Complex.smul_im,smul_eq_mul]; ring
  simp only [rawP,Pi.smul_apply,sumLabel,diffLabel,← smul_add,← smul_sub,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  split <;> ring

theorem rawQ_canonical (x p : Coord) :
    rawQ b ρ 1 (canonical b ρ x p) = slots x := by rw [canonical,rawQ_scale,decodeQ]

theorem rawP_canonical (x p : Coord) :
    rawP b ρ 1 (canonical b ρ x p) = slots p := by rw [canonical,rawP_scale,decodeP]

private theorem area_identity (u w E x y p q : ℝ) (hu : 0 < u) (hw : 0 < w) :
    ‖u • (⟨(E*w*x/u - E*q/(u*w))/2,(E*p/(u*w) + E*w*y/u)/2⟩ : ℂ)‖^2 -
      ‖u • (⟨(E*w*x/u + E*q/(u*w))/2,(E*p/(u*w) - E*w*y/u)/2⟩ : ℂ)‖^2 =
      -(E*x * (E*q) - E*y * (E*p)) := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  field_simp
  ring

theorem sign_difference (x p : Coord) (i : Site) :
    ‖canonical b ρ x p (.inr (i,true))‖^2 - ‖canonical b ρ x p (.inr (i,false))‖^2 =
      -angular i (coefficient x.2) (coefficient p.2) := by
  have he : LatticeAtlas.envelope (idx i 1) = LatticeAtlas.envelope (idx i 0) := by
    simp only [LatticeAtlas.envelope,LatticeAtlas.length,TensorForm.K,idx]
  simp only [canonical,Pi.smul_apply,encode,qr,TorusAtlas.Clip.pi,angular,coefficient,he]
  exact area_identity b.unit (b.width i) (LatticeAtlas.envelope (idx i 0))
    (x.2 (idx i 0)) (x.2 (idx i 1)) (p.2 (idx i 0)) (p.2 (idx i 1))
    b.positive (b.pos i)

theorem paired_eq (x p : Coord) (j : I) (i : Site) :
    paired (canonical b ρ x p) j i =
      -((i.1.val j:ℝ) * angular i (coefficient x.2) (coefficient p.2)) := by
  rw [paired,sign_difference,neg_mul,mul_comm]

variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

theorem sum (hd : Ball s u.t d) (j : I) :
    HasSum (paired (canonical b ρ d.2.1 d.2.2) j) (-u.charge d j) := by
  exact (u.charge_sum hd j).neg.congr_fun fun i => paired_eq b ρ _ _ j i

theorem balanced_iff (hd : Ball s u.t d) :
    Balanced (canonical b ρ d.2.1 d.2.2) ↔ LatticeExact.Vacuum c (u.z d) (u.W d) := by
  rw [u.vacuum_iff hd]
  constructor
  · intro h
    funext j
    exact neg_eq_zero.mp ((sum b ρ u hd j).unique (h j))
  · intro h j
    simpa only [h,Pi.zero_apply,neg_zero] using sum b ρ u hd j

theorem prepare (hd : Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d)) :
    ∃ ψ : ℝ → ↥neutral, Initialized (canonical b ρ d.2.1 d.2.2) ψ :=
  ((balanced_iff b ρ u hd).mpr hv).initialize

theorem fixed (hd : Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (hα : SquareSummable (canonical b ρ d.2.1 d.2.2)) :
    Localized (canonical b ρ d.2.1 d.2.2) (Fixed.packet _ hα) :=
  Fixed.localized hα ((balanced_iff b ρ u hd).mpr hv)

#print axioms canonical_eq
#print axioms sign_difference
#print axioms balanced_iff
#print axioms prepare
#print axioms fixed
end Chart

end ADM.Quantum.AntiWick.Infinite.Packet
