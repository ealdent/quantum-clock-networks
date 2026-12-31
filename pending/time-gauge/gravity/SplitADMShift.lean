import SplitADMPairing

/-! Actual Hamiltonian vector field of the shifted spatial generator and
the two-shift bracket, allowing every symmetric field, including singular
metrics. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rate_sym (X : Vec R) {P : Tensor R} (hp : Sym P) : Sym (momentumRate chart X P) := by
  intro i j
  simp only [momentumRate, Pi.add_apply, Pi.smul_apply, up_sym chart X P hp i j, hp i j]

theorem shift_change (x : Data) (X : Vec R) (H Y : Tensor R) :
    avg (pair (slope (shift X) x false) H + pair (slope (shift X) x true) Y) =
    avg (pair (project Y) (lie chart X (metric x)) +
      pair (momentum x) (lie chart X (project H))) := by
  have hp := TracksT.line (momentum x) (project Y)
  have hq := TracksT.line (metric x) (project H)
  have h := (hp.pair (hq.lie X)).average
  rw [lieJet_eq, jetPair_eq] at h
  have he := gen_derivative (shift X) x H Y
  simp only [gen, val_shift, metric_line, momentum_line] at he
  exact he.unique h

private theorem lie_zero (X : Vec R) : lie chart X 0 = 0 := by
  funext i j
  simp [lie]

private theorem lie_adjoint (X : Vec R) (P H : Tensor R) :
    avg (pair (momentumRate chart X P) H) + avg (pair P (lie chart X H)) = 0 := by
  rw [← map_add, momentum_lie]
  exact each_density chart X Torus.cell _

theorem shift_p (X : Vec R) (x : Data) :
    slope (shift X) x true = lie chart X (metric x) := by
  apply tensor_separates
  intro Y
  have h := shift_change x X 0 Y
  rw [pair_zero, zero_add, project_zero, lie_zero, pair_zero, add_zero,
    project_pair (lie_sym chart X _ (metric_sym x)), pair_comm Y] at h
  exact h

private theorem pair_neg {S : Type} [CommRing S] (A B : Tensor S) : pair (-A) B = -pair A B := by simp [pair]

theorem shift_q (X : Vec R) (x : Data) :
    slope (shift X) x false = -(momentumRate chart X (momentum x)) := by
  apply tensor_separates
  intro H
  have h := shift_change x X H 0
  rw [pair_zero, add_zero, project_zero, zero_pair, zero_add] at h
  have e := lie_adjoint X (momentum x) (project H)
  rw [pair_comm _ (project H), project_pair (rate_sym X (momentum_sym x)), pair_comm H] at e
  rw [h, pair_neg, map_neg]
  linarith

theorem along_shift (e : E) (X : Vec R) (x : Data) :
    pb e (shift X) x =
      avg (pair (slope e x false) (lie chart X (metric x)) +
        pair (slope e x true) (momentumRate chart X (momentum x))) := by
  rw [pb_eq, shift_p, shift_q, pair_comm _ (-_), pair_neg, pair_comm (momentumRate _ _ _),
    sub_neg_eq_add]

theorem shift_shift (X Y : Vec R) (x : Data) :
    pb (shift X) (shift Y) x = gen (shift (chart.br X Y)) x := by
  rw [along_shift, shift_change, project_eq (lie_sym chart Y _ (metric_sym x)),
    project_eq (rate_sym Y (momentum_sym x)), gen, val_shift, ← lie_br, pair_sub,
    map_add, map_sub]
  linarith [lie_adjoint Y (momentum x) (lie chart X (metric x))]

#print axioms rate_sym
#print axioms shift_change
#print axioms shift_p
#print axioms shift_q
#print axioms along_shift
#print axioms shift_shift

end ADM.SplitADM
