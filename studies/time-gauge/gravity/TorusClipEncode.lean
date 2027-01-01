import TorusClipInner

/-! # Inverse labels for arbitrary canonical data, without summability hypotheses -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open LatticeCharge (idx)

def qr (x : Coord) (i : Site) (k : Fin 2) :=
  envelope (idx i 0) * b.width i * x.2 (idx i k) / b.unit
def pi (p : Coord) (i : Site) (k : Fin 2) :=
  envelope (idx i 0) * p.2 (idx i k) / (b.unit * b.width i)

def encode (x p : Coord) : Labels
  | .inl g => ⟨ρ.val * x.1 g / (Real.sqrt 2 * b.unit),
                p.1 g / (Real.sqrt 2 * b.unit * ρ.val)⟩
  | .inr (i,true) => ⟨(qr b x i 0 - pi b p i 1)/2, (pi b p i 0 + qr b x i 1)/2⟩
  | .inr (i,false) => ⟨(qr b x i 0 + pi b p i 1)/2, (pi b p i 0 - qr b x i 1)/2⟩

theorem sums (x p : Coord) (i : Site) :
    sumLabel (encode b ρ x p) i = ⟨qr b x i 0,pi b p i 0⟩ ∧
    diffLabel (encode b ρ x p) i = ⟨-(pi b p i 1),qr b x i 1⟩ := by
  constructor <;> apply Complex.ext <;> simp only [sumLabel,diffLabel,encode,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring


theorem decodeQ (x p : Coord) : rawQ b ρ b.unit (encode b ρ x p) = slots x := by
  have hd := b.positive
  have hr := ρ.property
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine Prod.ext (funext fun g => ?_) (funext fun i => funext fun k => ?_)
  · simp only [rawQ,encode,slots]; field_simp
  · have hw := b.pos i
    have he := LatticeAtlas.envelope_pos (idx i 0)
    fin_cases k <;> simp [rawQ,(sums b ρ x p i).1,(sums b ρ x p i).2,qr,slots] <;> field_simp


theorem decodeP (x p : Coord) : rawP b ρ b.unit (encode b ρ x p) = slots p := by
  have hd := b.positive
  have hr := ρ.property
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine Prod.ext (funext fun g => ?_) (funext fun i => funext fun k => ?_)
  · simp only [rawP,encode,slots]; field_simp
  · have hw := b.pos i
    have he := LatticeAtlas.envelope_pos (idx i 0)
    fin_cases k <;> simp [rawP,(sums b ρ x p i).1,(sums b ρ x p i).2,pi,slots] <;> field_simp

#print axioms decodeQ
#print axioms decodeP

end ADM.Quantum.TorusAtlas.Clip
