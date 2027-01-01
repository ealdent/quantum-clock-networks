import TorusQuadraticSequenceClosed

/-! # Calibrated physical readings and their quadratic limits -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {K : Set ↥neutral}

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- A reading has an actual input operator and a limiting operator at each
time. Joint continuity of the limiting action controls the compact sets of
vectors produced by the remaining factors of a word. -/
structure Letter where
  source : Reading a → End
  target : Reading a → End
  bound : ℝ
  bounded : ∀ t, ‖source t‖ ≤ bound
  joint : Continuous (fun z : Reading a × ↥neutral => target z.1 z.2)
  approx : ∀ {K : Set ↥neutral} {ε : ℝ}, IsCompact K → 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a,
      ‖pull (clockU (atPlanck β h) ρ w) (source t) t.val t.val x - target t x‖ < ε

/-- A strongly continuous, uniformly bounded detector on one finite set of sites. -/
def finite {P : ℝ → End} (hp : ∀ t, |t| ≤ a → Supported A (P t))
    (hb : ∀ t, |t| ≤ a → ‖P t‖ ≤ C)
    (hc : ∀ x : ↥neutral, ContinuousOn (fun t => P t x) (Icc (-a) a)) :
    Letter ρ w where
  source t := P t.val
  target t := transport s c A 0 t.val (P t.val)
  bound := C
  bounded t := hb t.val t.property
  joint := continuous_transport s c A (P:=fun t : Reading a => P t.val)
    (fun t => hb t.val t.property) (reading_continuous hc)
    continuous_fst (continuous_subtype_val.comp continuous_fst) continuous_snd
  approx := by
    intro K ε hK he
    filter_upwards [variable_limit ρ w hp hb hc hK he] with h hh β hm x hx t
    exact hh β hm x hx t.val t.property

/-- A single finite-support operation, with no separate assumption on the adjoint. -/
def fixed {P : End} (hp : Supported A P) : Letter ρ w :=
  finite ρ w (P:=fun _ => P) (C:=‖P‖) (fun _ _ => hp) (fun _ _ => le_rfl)
    (fun _ => continuousOn_const)

/-- Any one operator in the norm completion of the wave algebra. -/
def closed (P : completed) : Letter ρ w where
  source _ := P.val
  target t := (closedDynamics w (origin w) t P).val
  bound := ‖P.val‖
  bounded _ := le_rfl
  joint := continuous_apply (P:=fun t : Reading a => (closedDynamics w (origin w) t P).val)
    (C:=‖P.val‖) (fun t => (closedDynamics_norm w (origin w) t P).le)
    (closed_continuous w P) continuous_fst continuous_snd
  approx := by
    intro K ε hK he
    filter_upwards [closed_limit ρ w P hK he] with h hh β hm x hx t
    exact hh β hm x hx t.val t.property

#print axioms finite
#print axioms fixed
#print axioms closed

end ADM.Quantum.Osgood.Quadratic.Sequence
