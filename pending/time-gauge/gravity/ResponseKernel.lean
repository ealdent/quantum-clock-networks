import ResponseConjugate

/-! # The scalar block of the inverse Einstein–scalar supermetric -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def vert {A : Type} [Zero A] (a : A) : J → A := pack (0,a)

def block (a : R) : Module.End ℝ (Fields J) where
  toFun p := vert (a * p none)
  map_add' p q := by
    funext j
    cases j
    · exact mul_add _ _ _
    · exact (zero_add (0 : R)).symm
  map_smul' c p := by
    funext j
    cases j
    · exact mul_smul_comm c a (p none)
    · exact (smul_zero c).symm

theorem block_pair (a : R) (p q : Fields J) :
    pairing p (block a q) = avg (p none * (a * q none)) := by
  rw [pairing_unpack]
  change avg (pair (unpack p).1 (0 : Tensor R) + p none * (a * q none)) = _
  rw [pair_zero,zero_add]

theorem zero_velocity (z : Q) (v : Fields J) : region.velocity z 0 v = 0 := by
  simpa only [map_zero] using region.velocity_const z v 0

def pureBlock (a : L) : region.Kernel where
  act p := vert (a * p none)
  A z := block (region.read z a)
  dA z h p := block (region.velocity z a h) p
  sym z p q := by rw [block_pair,block_pair]; congr 1; ring
  read z p := by
    funext j
    cases j
    · exact map_mul (region.read z) a (p none)
    · exact map_zero (region.read z)
  diff z p h := by
    funext j
    cases j
    · exact region.velocity_mul z a (p none) h
    · exact (zero_velocity z h).trans (zero_add (0 : R)).symm

def coefficient (r : R) : L := Half.lapse r * half L * metric.w

def scalarNormal (r : R) : region.calculus.Normal := region.normal (pureBlock (coefficient r)) 0

def kinetic (r : R) : Op := Calculus.H region.locality (scalarNormal r)

def gravity (r : R) : Op := Half.halfK r - kinetic r

theorem coefficient_read (z : Q) (r : R) : region.read z (coefficient r) =
    r * region.read z Half.factor * half R * (g z).w := by
  simp only [coefficient,map_mul,Half.read_lapse,half,AlgHom.commutes,read_w]

theorem scalar_gamma (z : Q) (r : R) (a b : L) :
    region.calculus.value z ((scalarNormal r).N a b) =
      avg (region.mom z a none * (region.read z (coefficient r) * region.mom z b none)) := by
  rw [((scalarNormal r).sym z).on_atom]
  exact block_pair _ _ _

#print axioms block_pair
#print axioms pureBlock
#print axioms coefficient_read
#print axioms scalar_gamma

end ADM.Quantum.Response
