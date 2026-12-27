import Formal.ClockInterveneMarked

/-! Two memory links with additive energies. Four deterministic
labels on each link suffice, for arbitrary finite real spectra. The
labels need not recover either energy or their sum. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {X Y I : Type}

def paired (f : X → I) (g : Y → I) (m : X × Y) := (f m.1,g m.2)

def color (x : ℝ) : Fin 4 := ⟨(⌊x⌋ % 4).toNat, by omega⟩
def band (δ : ℝ) (x : ℝ) := color (2*x/δ)

/-- If real sums differ by two then the sums of their floors differ
by one, two or three. Matching both remainders is impossible. -/
theorem different {a b c d : ℝ} (u : a+b = c+d+2) :
    ¬ (color a = color c ∧ color b = color d) := by
  rintro ⟨p,q⟩
  have r := congrArg Fin.val p
  have s := congrArg Fin.val q
  simp only [color] at r s
  have hi : (⌊a⌋:ℝ) + ⌊b⌋ < ⌊c⌋ + (⌊d⌋:ℝ) + 4 := by
    linarith [Int.floor_le a,Int.floor_le b,Int.lt_floor_add_one c,Int.lt_floor_add_one d]
  have lo : (⌊c⌋:ℝ) + ⌊d⌋ < ⌊a⌋ + (⌊b⌋:ℝ) := by
    linarith [Int.floor_le c,Int.floor_le d,Int.lt_floor_add_one a,Int.lt_floor_add_one b]
  have k : ⌊a⌋ + ⌊b⌋ < ⌊c⌋ + ⌊d⌋ + 4 := by exact_mod_cast hi
  have l : ⌊c⌋ + ⌊d⌋ < ⌊a⌋ + ⌊b⌋ := by exact_mod_cast lo
  omega

def bands (E : X → ℝ) (G : Y → ℝ) (δ : ℝ) :=
  paired (band δ ∘ E) (band δ ∘ G)

theorem different_bands (E : X → ℝ) (G : Y → ℝ) {δ : ℝ} (p : δ ≠ 0)
    {m n : X × Y} (u : sumLaw E G m = sumLaw E G n + δ) :
    bands E G δ m ≠ bands E G δ n := by
  intro e
  apply different (a := 2*E m.1/δ) (b := 2*G m.2/δ)
    (c := 2*E n.1/δ) (d := 2*G n.2/δ) _ (Prod.mk.inj e)
  unfold sumLaw at u
  field_simp
  linarith

theorem cannot_hide (E : X → ℝ) (G : Y → ℝ)
    (L : I → ℝ) {i j : I} (a : L i < L j) :
    ¬ RoomFor L (sumLaw E G) (bands E G (L j - L i)) := by
  rintro ⟨t,l,p⟩
  obtain ⟨m,b,c⟩ := p i
  obtain ⟨n,d,e⟩ := p j
  exact different_bands E G (sub_pos.mpr a).ne' (m := m) (n := n)
    (by linarith) (c.trans e.symm)

theorem four_each [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]
    (E : X → ℝ) (G : Y → ℝ) {h : I → ℝ} (e : Function.Injective h)
    {i j : I} (a : h i < h j) :
    ¬ CanPass h (sumLaw E G) (bands E G (required h j - required h i)) := by
  rw [record_iff e]
  exact cannot_hide E G (required h) (i := i) (j := j) (by unfold required; linarith)

end ClockNetwork.Intervene.Carrier
