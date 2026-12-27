import Formal.RingSend

/-!
The entire concentration protocol on the padded physical input. For
each record the corrected hub row induces the desired joint bra times
one scalar independent of the sensing word. Zero-probability records
are included. No postselection is used.
-/
noncomputable section
namespace RingConcentrate
open RingObservation RingStation RingTensor RingGraph RingStar RingFrames
open RingProduct RingSend RingCap RingReceiver RingRun

variable {E L : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} (S : Star R L)

def hub (r : E → Message L) (b : Finset E → ℂ) (x : Input L) :=
  let s := (S.decode (offsets r)).symm x
  flips S r s * b s

def table (r : E → Message L) (b : Finset E → ℂ) : Rows E (Input L) :=
  Function.update (fun i => row S i (r i)) S.hub (hub S r b)

omit [Nonempty E] in
theorem at_hub (r : E → Message L) (b : Finset E → ℂ) (s : Finset E) :
    hub S r b (S.port (offsets r) s) = flips S r s * b s := by
  have h : S.port (offsets r) s = S.decode (offsets r) s := rfl
  rw [h]
  simp [hub]

theorem conditional (r : E → Message L) :
    Frame (fun i => hub S r (rows R i)) :=
  transport (complete R) (S.decode (offsets r)).symm _ (fun _ => flips_norm S r _)

omit [Nonempty E] in
theorem term (r : E → Message L) (b : Finset E → ℂ) (s : Finset E) (f : Aux L) :
    (∏ i, table S r b i (basis R S.pairs (s,f) i)) =
    if S.padded (offsets r) ∧ f = S.picked (offsets r) s then
      (1 / 2 : ℂ)^(Fintype.card E - 1) * b s else 0 := by
  have d :
      (∏ i ∈ Finset.univ.erase S.hub, table S r b i (basis R S.pairs (s,f) i)) =
      ∏ i ∈ Finset.univ.erase S.hub, row S i (r i) (atSite R S.pairs s f i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [table,Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rfl
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ S.hub),d,heard]
  split
  · rename_i h
    rw [h.2,table,Function.update_self]
    change _ * hub S r b (S.port (offsets r) s) = _
    rw [at_hub]
    linear_combination ((1 / 2 : ℂ)^(Fintype.card E - 1) * b s) * flips_square S r s
  · rw [zero_mul]

def scale (r : E → Message L) : ℂ :=
  if S.padded (offsets r) then
    (↑(coeff (Aux L)) : ℂ) * (1 / 2 : ℂ)^(Fintype.card E - 1)
  else 0

omit [Nonempty E] in
theorem induced (r : E → Message L) (b : Finset E → ℂ) :
    signal (basis R S.pairs) (table S r b) = fun s => scale S r * b s := by
  funext s
  simp only [signal,reduceBra,term,scale]
  by_cases ok : S.padded (offsets r)
  · simp [ok,mul_assoc]
  · simp [ok]

theorem perfect : Perfect (basis R S.pairs) R (identity E _) := by
  apply one_way S.hub (row S) (fun j _ => frame _ j)
    (fun r i => hub S r (rows R i)) (conditional S)
  intro r i
  refine ⟨report R i,?_⟩
  change Aligned (signal (basis R S.pairs) (table S r (rows R i))) _
  rw [induced]
  exact scaled (aligned R i) _

theorem optimal : RingInstruments.Procedure (basis R S.pairs) R (identity E _)
    (fun _ => RingScore.optimum (Fintype.card E)) := by
  have h := perfect S
  rwa [Perfect,initial _ S.many] at h

end RingConcentrate
