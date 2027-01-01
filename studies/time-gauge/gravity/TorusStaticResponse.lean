import TorusStaticOrigin

/-! # The momentum derivative and all its transverse traceless readings -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

abbrev path (r : ℝ) (e : Hom) (x p : Coord) : ℝ → TorusAtlas.State :=
  line (staticState r e) x p

abbrev shape (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) (t : ℝ) :=
  u.core (path r e x p t)

abbrev shiftedP (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) (t : ℝ) :=
  u.P (path r e x p t)

@[simp] theorem shape_zero (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) :
    shape u r e x p 0 = center u e r := by rw [shape,path,TorusAtlas.line_zero]

def response (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) : Tensor R := by
  classical
  exact if hd : Ball s u.t (staticState r e) then
    (TorusAtlas.tensor_jet (f:=u.P) (u.analytic_P hd) (0,x,p)).choose else 0

variable (hd : Ball s u.t (staticState r e)) (x p : Coord)
include hd

theorem affine :
    ∀ᶠ t in 𝓝 (0:ℝ), (g (shape u r e x p t)).q = (g (center u e r)).q + t • frame x := by
  filter_upwards [TorusAtlas.line_inside u hd x p] with t ht
  rw [shape,center,u.metric,u.metric,path,u.X_eq ht,u.X_eq hd]
  simp only [line,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    map_add frame,map_smul frame,add_assoc]

theorem metric_jet :
    MatJet (fun t => (g (shape u r e x p t)).q) (frame x) := by
  intro i j
  refine (JetVariation.line ((g (center u e r)).q i j) (frame x i j)).congr ?_
  filter_upwards [affine hd x p] with t ht
  rw [ht]; rfl

theorem initial : shiftedP u r e x p 0 = 0 := by
  rw [shiftedP,path,TorusAtlas.line_zero,momentum_zero hd]

theorem response_jet : MatJet (shiftedP u r e x p) (response u r e x p) := by
  rw [response,dif_pos hd]
  exact (TorusAtlas.tensor_jet (f:=u.P) (u.analytic_P hd) (0,x,p)).choose_spec

theorem response_sym : Sym (response u r e x p) :=
  TorusModuli.Hamilton.Force.sym_jet (fun _ => u.sym _) (response_jet hd x p)

#print axioms affine
#print axioms metric_jet
#print axioms initial
#print axioms response_jet
#print axioms response_sym

end ADM.Quantum.Osgood.Static
