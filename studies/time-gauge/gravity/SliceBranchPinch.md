# A branch measurement compatible with the clock readout

Let \(P=P^*=P^2\) be an initial projection, \(U\) a unitary evolution,
and \(E_k\) an arbitrary finite POVM on a complex Hilbert space. The
protocol first measures the projection and then evolves and reads the
meter. In the initial Hilbert space its joint effects are

\[
  G_{+,k}=P U^* E_k U P,\qquad
  G_{-,k}=(1-P) U^* E_k U (1-P).
\]

`ADM.Slice.Branch.jointDetector` verifies this finite POVM.
`refined_branch` and `refined_meter` give the respective marginals
\(P,1-P\) and \(F_k=G_{+,k}+G_{-,k}\). All effects commute with
the initial \(P\). No pairwise commutation of the original meter
effects is required. `pinchDetector` implements the meter when the
initial binary label is discarded.

## Quantitative comparison

Take unit \(x,y\) and complex amplitudes satisfying
\(|\alpha|^2+|\beta|^2=1\), with
\(\|Px-x\|,\|Py\|\le\varepsilon\).
For \(z=\alpha x+\beta y\), `initial_norm_error` gives
\(\big|\|z\|^2-1\big|\le2\varepsilon\).
In particular \(z\ne0\) when \(\varepsilon<1/2\).
All statements use `normalized z`, which maps zero to zero by convention.
The bounds still hold algebraically at zero, but Born weights are
probabilities for the normalized nonzero input.

Compare the meter distribution on this superposition against the mixture

\[
 m_k=|\alpha|^2\langle Ux,E_k Ux\rangle
      +|\beta|^2\langle Uy,E_k Uy\rangle .
\]

The tagged comparison assigns the first summand to true and the second
to false. Neither summand projects the ideal evolved branch.
These are the bounds proved for every resolution.

| Outcome | Any event | Sum of absolute probability errors |
| --- | ---: | ---: |
| Meter only | \(3\varepsilon\) | \(6\varepsilon\) |
| Branch and meter | \(4\varepsilon\) | \(8\varepsilon\) |

The first column uses `pinch_mix` and `tagged_mix`. The second
uses `pinch_variation` and `tagged_variation`. The tagged event
can select distinct subsets of meter outcomes on each branch.
The factor of two in the second column comes from splitting the
signed errors into positive and negative parts.

The initial tag separates the two inputs with failure at most
\(\varepsilon^2\). Thus `detector_mix` applied to the joint measurement
bounds the normalized interference by \(2\varepsilon\).
For each pure input the two projected components are orthogonal.
The contraction \(2E(S)-1\) bounds the cross term by
\(\varepsilon\). Keeping a tag can also change the event selected on
the component of norm at most \(\varepsilon\). That component
contributes at most another \(\varepsilon\) in the uniform bound.

## Actual sample detector

`SliceBranchPinch` specializes to `Sample.Hilbert` and
`Sample.measurement K n` under the usual self-adjoint contraction
hypotheses. `pinched_povm`, `pinched_commute`, `pinched_mix`,
`pinched_variation_sharp` and `pinched_tagged` give the results above.
The constants are sufficient bounds with no optimality claim.

`direct_pinched` additionally assumes a late meter event accepting
\(Ux\) with probability at least \(1-\eta\) and \(Uy\) with
probability at most \(\eta\). The direct clock measurement on the
evolved superposition then differs from the pinched meter by at most
\(4\sqrt\eta+6\varepsilon\) in the sum of absolute errors.
This last result uses `sample_variation`. Initial separation alone
need not eliminate interference in a later direct measurement.
The theorem concerns the specified outcome laws and gives no
state-norm equivalence of superpositions and mixtures.
