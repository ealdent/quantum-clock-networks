import TorusShearVacPlane

/-! # The shear creation axis has explicit scale and momentum -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

def leg (S : Finset Site) : Mode S := Sum.inl 0

def X (z : Phase (Mode S)) : ℝ := b.unit / ρ.val * (z.2 (leg S)).re
def Y (z : Phase (Mode S)) : ℝ := b.unit * ρ.val * (z.2 (leg S)).im

/-- The Taylor argument that formally evaluates x at one. -/
def turn := 2*ρ.val/b.unit

theorem turn_pos : 0 < turn b ρ := div_pos (mul_pos zero_lt_two ρ.property) b.positive

theorem read_X (S : Finset Site) (r : ℝ) :
    Reads (leg S,true) (origin r) (turn b ρ) (fun z => (X b ρ z : ℂ)) 1 1 := by
  have he : ((b.unit / ρ.val : ℝ) : ℂ) * (1/2*↑(turn b ρ)) = 1 := by
    have hd := Complex.ofReal_ne_zero.mpr b.positive.ne'
    have hw := Complex.ofReal_ne_zero.mpr ρ.property.ne'
    rw [turn]
    push_cast
    field_simp
  have h := (reads_realX (leg S) r (turn b ρ)).scale ((b.unit / ρ.val : ℝ) : ℂ)
  rw [he] at h
  exact h.congr (Eventually.of_forall fun z => by simp [X])

def target (ρ : Width) : ℂ := Complex.I * (ρ.val:ℂ)^2

theorem target_ne : target ρ ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ρ.property.ne'))

theorem read_Y (S : Finset Site) (r : ℝ) :
    Reads (leg S,true) (origin r) (turn b ρ) (fun z => (Y b ρ z : ℂ)) (target ρ) (target ρ) := by
  have he : ((b.unit * ρ.val : ℝ) : ℂ) * (Complex.I/2*↑(turn b ρ)) = target ρ := by
    have hd := Complex.ofReal_ne_zero.mpr b.positive.ne'
    rw [turn,target]
    push_cast
    field_simp
  have h := (reads_imagY (leg S) r (turn b ρ)).scale ((b.unit * ρ.val : ℝ) : ℂ)
  rw [he] at h
  exact h.congr (Eventually.of_forall fun z => by simp [Y])

theorem decode_plane (z : Phase (Mode S)) (r : ℝ) :
    TorusQuantum.decode b ρ S (plane (leg S) r z) = line S r (X b ρ z) (Y b ρ z) := by
  have hw : wavePhase S (plane (leg S) r z) = origin r := by
    refine Prod.ext (by rw [plane_eq]; rfl) ?_
    funext j
    change (plane (leg S) r z).2 (.inr j) = 0
    simp [plane_eq,leg]
  rw [TorusQuantum.decode_apply,hw,b.decode_origin,plane_eq,line]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext j
    by_cases h : j = 0
    · subst j
      simp [shearQ,shear,X,leg]
      ring
    · simp [shearQ,shear,leg,h]
  · funext j
    by_cases h : j = 0
    · subst j
      simp [shearP,shear,Y,leg]
      ring
    · simp [shearP,shear,leg,h]

theorem radial_plane (z : Phase (Mode S)) (r : ℝ) :
    radial (plane (leg S) r z) = Complex.normSq (z.2 (leg S)) := by
  rw [radial,plane_eq,Finset.sum_eq_single_of_mem (leg S) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

theorem plane_value (u : TorusModuli.Chart S s c) (r : ℝ) (z : Phase (Mode S)) :
    mask (leg S) z * (TorusQuantum.kernel b ρ u ∘ plane (leg S) r) z =
      (u.H (line S r (X b ρ z) (Y b ρ z)) : ℂ) := by
  rw [Function.comp_apply,TorusQuantum.kernel,decode_plane,radial_plane,Complex.ofReal_mul,
    Complex.ofReal_exp,mask,minusRadius,coord_apply,Complex.mul_conj,neg_one_mul,
    ← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem line_reads (u : TorusModuli.Chart S s c) {v d : ℂ}
    (hf : Reads (leg S,true) (origin r) (turn b ρ) (TorusQuantum.kernel b ρ u) v d) :
    Reads (leg S,true) (origin r) (turn b ρ)
      (fun z => (u.H (line S r (X b ρ z) (Y b ρ z)) : ℂ)) v d := by
  have h := (reads_mask (leg S) r (turn b ρ)).mul hf.restrict
  rw [one_mul,zero_mul,one_mul,zero_add] at h
  exact h.congr (Eventually.of_forall fun z => (plane_value b ρ u r z).symm)

#print axioms read_X
#print axioms read_Y
#print axioms decode_plane
#print axioms line_reads

end ADM.Quantum.TorusShearVac
