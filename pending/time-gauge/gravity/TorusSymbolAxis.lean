import TorusSymbolExtension

/-! # A charge detected at arbitrarily small canonical wave data -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def point (s : ℝ) (j : I) (r : ℝ) : TorusAtlas.State :=
  (s, r • TorusAtlas.wave (axis j) 0, r • TorusAtlas.wave (axis j) 1)

theorem point_near (s : ℝ) (j : I) :
    Tendsto (point s j) (𝓝[>] 0) (𝓝 (s,0,0)) := by
  have h : Continuous (point s j) := by unfold point; fun_prop
  simpa [point] using (h.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem coefficient_at (r : ℝ) (i l : Site) (x y : Fin 2) :
    coefficient (r • (TorusAtlas.wave i x).2) (idx l y) =
      if l = i ∧ y = x then r else 0 := by
  have he : idx l y = idx i x ↔ l = i ∧ y = x := by
    constructor
    · intro h
      exact ⟨congrArg LatticeAtlas.site h,congrArg (fun z => z.2.2) h⟩
    rintro ⟨rfl,rfl⟩; rfl
  change coefficient (r • TorusAtlas.tone i x) _ = _
  rw [show coefficient (r • TorusAtlas.tone i x) (idx l y) =
      r * coefficient (TorusAtlas.tone i x) (idx l y) by
    simp only [coefficient,BoundedContinuousFunction.smul_apply,smul_eq_mul,mul_left_comm]]
  simp only [TorusAtlas.tone_coeff,he]
  split <;> simp

theorem charge_at {j : I} {r : ℝ} (hd : Ball s u.t (point s j r)) :
    u.charge (point s j r) j = r^2 := by
  refine (u.charge_sum hd j).unique ?_
  let y := point s j r
  let f := fun i : Site => (i.1.val j:ℝ) * LatticeCharge.angular i
    (coefficient y.2.1.2) (coefficient y.2.2.2)
  have h (i : Site) (hi : i ∉ ({axis j} : Finset Site)) : f i = 0 := by
    have hn : i ≠ axis j := fun e => hi (Finset.mem_singleton.mpr e)
    simp [f,y,point,LatticeCharge.angular,coefficient_at,hn]
  have he : ∑ i ∈ ({axis j} : Finset Site), f i = r^2 := by
    simp [f,y,point,LatticeCharge.angular,coefficient_at,axis,sq]
  exact he ▸ hasSum_sum_of_ne_finset_zero (s:={axis j}) (f:=f) h

#print axioms point_near
#print axioms coefficient_at
#print axioms charge_at

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
