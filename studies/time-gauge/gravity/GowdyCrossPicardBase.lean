import GowdyCrossCauchy

/-! # Periodic strips and the linearized null-field system -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real

/-- A spatially periodic continuous strip. -/
structure OnStrip (u : Bundle) (l r : ℝ) : Prop where
  cont : ∀ i, ContinuousOn (u i) (Icc l r ×ˢ Set.univ)
  periodic : ∀ i t, t ∈ Icc l r → Function.Periodic (fun x => u i (t,x)) (2*π)

def BoundedBy (u : Bundle) (l r B : ℝ) : Prop :=
  ∀ i t x, t ∈ Icc l r → |u i (t,x)| ≤ B

def Along (u h : Bundle) (l r : ℝ) : Prop :=
  ∀ i t x, t ∈ Icc l r → HasDerivWithinAt
    (fun b => u i (b,x+speed i.1*(b-t))) (h i (t,x)) (Icc l r) t

def source (u : Bundle) : Bundle :=
  fun i p => force p.1 (value u p.1 p.2) i

def variation (u v : Bundle) : Bundle :=
  fun i p => -(v (true,i.2) p + v (false,i.2) p)/(2*p.1) +
    if i.2 then v (i.1,false) p * u (!i.1,false) p + u (i.1,false) p * v (!i.1,false) p
    else -(v (i.1,true) p * u (!i.1,false) p + u (i.1,true) p * v (!i.1,false) p)

def LinearExistence : Prop :=
  ∀ {u : Bundle} {l r s : ℝ}, OnStrip u l r → 0 < l → s ∈ Icc l r →
    ∀ f : Profile, Initial f → ∃ v : Bundle,
    OnStrip v l r ∧ Along v (variation u v) l r ∧ Starts v s f

variable {u : Bundle} {l r : ℝ}

theorem Solves.strip (h : Solves u l r) : OnStrip u l r := ⟨h.cont,h.periodic⟩

theorem Solves.along (h : Solves u l r) : Along u (source u) l r := h.advect

#print axioms Along
#print axioms variation
#print axioms LinearExistence
#print axioms Solves.strip
#print axioms Solves.along

end ADM.Gowdy.Cross.Char
