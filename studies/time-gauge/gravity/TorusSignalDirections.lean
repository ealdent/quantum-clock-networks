import TorusSignalPanel
import TorusAtlasUnits

/-! # Calibrated, weakened unit directions used by the anti-Wick symbol -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusAtlas (State weaken shearUnit)

def shearQ (ρ : TorusQuantum.Width) (g : Fin 5) : TorusAtlas.State :=
  (Real.sqrt 2 / ρ.val) • weaken (0,shearUnit g,0)

def shearP (ρ : TorusQuantum.Width) (g : Fin 5) : TorusAtlas.State :=
  (Real.sqrt 2 * ρ.val) • weaken (0,0,shearUnit g)

def waveQ (b : ScaleTT.Frame) (j : Site) (i : Fin 2) : TorusAtlas.State :=
  (b.width j)⁻¹ • weaken (0,TorusAtlas.wave j i,0)

def waveP (b : ScaleTT.Frame) (j : Site) (i : Fin 2) : TorusAtlas.State :=
  b.width j • weaken (0,0,TorusAtlas.wave j i)

#print axioms shearQ
#print axioms waveP
end ADM.Quantum.AntiWick.Infinite.Signal
