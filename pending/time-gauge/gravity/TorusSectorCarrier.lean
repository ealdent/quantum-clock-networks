import TorusSectorBox

/-! # Compactness of the entire fixed-scale label set in the raw product topology -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open TensorForm (Index)
open Chart (canonical)
variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open TorusAtlas.Clip (qr encode)

theorem mk_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Complex.mk (f x) (g x)) := by
  have h : (fun x => Complex.mk (f x) (g x)) =
      (fun x => (f x : ℂ) + (g x : ℂ) * Complex.I) := by
    funext x
    exact (Complex.re_add_im _).symm
  rw [h]
  fun_prop

def packed (a : ℝ) (w : Box a × Box a) := canonical b ρ (load w.1) (load w.2)

theorem packed_cont (a : ℝ) : Continuous (packed b ρ a) := by
  apply continuous_pi
  intro i
  rcases i with k|⟨i,(_|_)⟩ <;>
    simp only [packed,Chart.canonical_eq,encode,qr,TorusAtlas.Clip.pi,load_shear,load_wave] <;>
    apply mk_cont <;> fun_prop

def carrier (a : ℝ) : Set Labels := Set.range (packed b ρ a)

theorem carrier_compact (a : ℝ) : IsCompact (carrier b ρ a) :=
  isCompact_range (packed_cont b ρ a)

theorem carrier_iff (ha : 0 ≤ a) (s : ℝ) {z : Labels} :
    z ∈ carrier b ρ a ↔ ∃ x p : Coord,
      (s,x,p) ∈ domain s a ∧ canonical b ρ x p = z := by
  constructor
  · rintro ⟨⟨v,w⟩,rfl⟩
    exact ⟨load v,load w,domain_iff.mpr ⟨by simpa using ha,load_bound ha v,load_bound ha w⟩,rfl⟩
  rintro ⟨x,p,hd,rfl⟩
  obtain ⟨v,rfl⟩ := load_onto ha (domain_iff.mp hd).2.1
  obtain ⟨w,rfl⟩ := load_onto ha (domain_iff.mp hd).2.2
  exact ⟨(v,w),rfl⟩

#print axioms packed_cont
#print axioms carrier_compact
#print axioms carrier_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
