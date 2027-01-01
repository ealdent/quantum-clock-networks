import LocalAlgebra
import ADMComplete
import ADMCovariance
import FluxSectors

/-! # Configuration space of a spatial metric and a scalar on the three-torus

The scalar is independent of the metric. All nine tensor slots participate
in the density pairing. The only identifications of the tangent directions
come from transposition. The leading principal minors are required to be
positive at every point, with no preset lower bound or Fourier cutoff.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

abbrev J := Option (I × I)

def pack {S : Type} (v : Symbol.Field S) : J → S
  | none => v.2
  | some (i,j) => v.1 i j

def unpack {S : Type} (u : J → S) : Symbol.Field S :=
  (fun i j => u (some (i,j)), u none)

@[simp] theorem unpack_pack {S : Type} (p : Symbol.Field S) : unpack (pack p) = p := rfl

@[simp] theorem pack_unpack {S : Type} (h : J → S) : pack (unpack h) = h := by
  funext j
  cases j <;> rfl

def packEquiv : Symbol.Field R ≃ₗ[ℝ] Fields J where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack
  map_add' p h := by funext j; cases j <;> rfl
  map_smul' r h := by funext j; cases j <;> rfl

def packLinear : Symbol.Field R →ₗ[ℝ] Fields J := packEquiv.toLinearMap
def unpackLinear : Fields J →ₗ[ℝ] Symbol.Field R := packEquiv.symm.toLinearMap

@[simp] theorem packLinear_apply (p : Symbol.Field R) : packLinear p = pack p := rfl
@[simp] theorem unpackLinear_apply (h : Fields J) : unpackLinear h = unpack h := rfl

theorem pairing_pack (p h : Symbol.Field R) :
    Wheeler.pairing (pack p) (pack h) = Symbol.test integral p h := by
  rw [pairing_def, Fintype.sum_option, Fintype.sum_prod_type, add_comm]
  simp only [Symbol.test, Symbol.contract, pair, integral, map_add, map_sum, pack]

theorem pairing_unpack (p h : Fields J) :
    Wheeler.pairing p h = Symbol.test integral (unpack p) (unpack h) := by
  simpa only [pack_unpack] using pairing_pack (unpack p) (unpack h)

def swap : Equiv.Perm J := Equiv.optionCongr (Equiv.prodComm I I)

theorem swap_twice : Function.Involutive swap := by
  intro j
  cases j <;> rfl

private theorem projected_sym (h : Fields J) : Sym (unpack (project swap h)).1 := by
  intro i j
  change (2:ℝ)⁻¹ • (h (some (i,j)) + h (some (j,i))) =
    (2:ℝ)⁻¹ • (h (some (j,i)) + h (some (i,j)))
  rw [add_comm]

def minor₂ {S : Type} [CommRing S] (q : Tensor S) :=
  q 0 0 * q 1 1 - q 0 1 * q 1 0

def Admissible (q : Tensor R) : Prop :=
  Sym q ∧ (∀ x, 0 < eval x (q 0 0)) ∧ (∀ x, 0 < eval x (minor₂ q)) ∧ Torus.PositiveDet q

/-- Differentiating the actual determinant along any curve with controlled
spatial jets gives exactly the cofactor contraction. -/
theorem det_jet {q : ℝ → Tensor R} {u : Tensor R}
    (h : ∀ i j, JetVariation (fun t => q t i j) (u i j)) :
    JetVariation (fun t => det (q t)) (pair (cof (q 0)) u) := by
  have e := congrArg Prod.snd (det_expansion (q 0) u)
  rw [← show (detJet (jetT (q 0) u)).2 = pair (cof (q 0)) u from e]
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
    ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
    ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

theorem admissible_line {q h : Tensor R} (hq : Admissible q) (hs : Sym h) :
    ∀ᶠ t : ℝ in 𝓝 0, Admissible (q + t • h) := by
  have u (i j : I) : JetVariation (fun t : ℝ => (q + t • h) i j) (h i j) :=
    JetVariation.line _ _
  have a := (u 0 0).base.positive (by simpa only [zero_smul, add_zero] using hq.2.1)
  have b := (((u 0 0).mul (u 1 1)).sub ((u 0 1).mul (u 1 0))).base.positive
    (by simpa only [minor₂, zero_smul, add_zero] using hq.2.2.1)
  have c := (det_jet (q := fun t : ℝ => q + t • h) u).base.positive
    (by simpa only [Torus.PositiveDet, zero_smul, add_zero] using hq.2.2.2)
  filter_upwards [a,b,c] with t ha hb hc
  refine ⟨?_,ha,hb,hc⟩
  intro i j
  simp only [Pi.add_apply, Pi.smul_apply, hq.1 i j, hs i j]

def region : Region J where
  flip := swap
  twice := swap_twice
  carrier := {z | Admissible (unpack z).1}
  near := fun _ hz h => admissible_line hz (projected_sym h)

abbrev Q := region.Config
abbrev L := region.Form

theorem project_sym (h : Fields J) : Sym (unpack (project region.flip h)).1 :=
  projected_sym h

theorem project_iff (h : Fields J) : project region.flip h = h ↔ Sym (unpack h).1 := by
  refine ⟨fun hp => hp ▸ project_sym h, fun hs => region.projected ?_⟩
  rintro (_ | ⟨i,j⟩)
  · rfl
  · exact hs j i

theorem project_pack (h : Symbol.Field R) (hs : Sym h.1) :
    project region.flip (pack h) = pack h := (project_iff _).mpr hs

/-- The curve used by the calculus agrees near zero with the unrestricted
straight line for every symmetric metric increment and scalar increment. -/
theorem move_line (z : Q) (h : Symbol.Field R) (hs : Sym h.1) :
    ∀ᶠ t : ℝ in 𝓝 0, (region.move z (pack h) t).val = z.val + t • pack h := by
  filter_upwards [region.near z.val z.property (pack h)] with t ht
  simp only [Region.move, dif_pos ht, project_pack h hs]

theorem admissible (z : Q) : Admissible (unpack z.val).1 := z.property

def g (z : Q) : Metric chart :=
  Torus.geometry (unpack z.val).1 (admissible z).1 (admissible z).2.2.2

def phi (z : Q) : R := (unpack z.val).2

theorem data_eq (z : Q) : pack ((g z).q,phi z) = z.val := pack_unpack z.val

theorem g_square (z : Q) : (g z).v * (g z).v = det (g z).q :=
  Torus.volume_sq _ (admissible z).2.2.2

theorem g_positive (z : Q) (x : Point) : 0 < eval x (g z).v :=
  Torus.volume_positive _ (admissible z).2.2.2 x

def config (q : Tensor R) (f : R) (h : Admissible q) : Q := ⟨pack (q,f),h⟩

def flat (f : R) : Q := config delta f (by
  refine ⟨delta_sym,?_,?_,?_⟩
  all_goals intro x; simp [minor₂, det, delta])

@[simp] theorem flat_q (f : R) : (g (flat f)).q = delta := rfl
@[simp] theorem flat_phi (f : R) : phi (flat f) = f := rfl

#print axioms pairing_pack
#print axioms det_jet
#print axioms admissible_line
#print axioms project_iff
#print axioms move_line
#print axioms g_positive
#print axioms flat_q
end ADM.Quantum
