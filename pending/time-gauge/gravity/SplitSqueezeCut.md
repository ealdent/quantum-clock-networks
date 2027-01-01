# Uniform squeezing on the common occupation cutoff

Import `SplitSqueezeCut` and open `ADM.Split.Squeeze`. The operator `op n d r` is the Wick evaluation of the uniform ADM normal in the squeezed system. Its vacuum column is `state n d r`.

The chart `squeezedChart d r P` first weights each original word by its real stretch factor and then expands the affine displacement. Every retained word is at most as long as the original. Consequently the operator is Gram-symmetric by the ordinary Fock chart identity, and its support grows by at most ten field applications per normal. Both statements hold for all real \(d,r\).

The operator `capped j d r` uses the existing \(\texttt{FiniteCut.cutoff}\ j\) and the Hilbert embedding \(J=\texttt{Finite.embed}\). It is finite-rank and self-adjoint for every \(j\). For each fixed polynomial \(v\), once its support lies in the seed at \(j\), `capped_power` gives

\[
   (\mathrm{capped}\ j\ d\ r)^k Jv
   =J\big((\mathrm{op}\ (\mathrm{W.index}\ j)\ d\ r)^k v\big)
   \qquad (10k\le j).
\]

The vacuum belongs to every seed. Thus the first column agrees at \(j\ge10\) and its second iterate agrees at \(j\ge20\). The Gram identity `capped_gram` uses separate degree budgets for the two sides, giving the second-iterate squared norm at \(j\ge20\). Neither the cutoff nor these thresholds depend on the squeeze parameters. Self-adjointness here concerns the finite cap only.
