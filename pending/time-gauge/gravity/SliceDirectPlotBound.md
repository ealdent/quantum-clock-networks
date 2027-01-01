# Automatic operator-norm regularity along plots

In `ADM.Slice.Direct`, let \(A(R)\) be a bounded complex-linear operator on
`Shift.H` for each surface \(R\). Assume only that for every \(\psi\),
the section \(R\mapsto A(R)\psi\) belongs to `full b S`. For a plot
\(Y:P\to\mathrm{Surface}\) smooth near the sites at \(p\), with \(Y(p)\)
good in the common patch, `plot_lipschitz` gives a neighborhood \(V\)
of \(p\) and \(K\ge0\) such that

\[
 \|A(Y(x))-A(Y(y))\|_{\mathrm{op}}\le K\,d(x,y)
 \qquad(x,y\in V).
\]

The parameter space may be any real normed space of the universe allowed
by `Plot`. `plot_continuous` and `line_continuous` give continuity on the
plot at \(p\) and along regular straight lines at zero.

1. `SliceDirectPlotBoundCompact` obtains local joint Lipschitz bounds in
   the frame parameter and the plot variable from the symbolic smoothness
   assumption. Compactness of the parameter band gives one bound and one
   plot neighborhood for the whole band.
2. `SliceDirectPlotBoundSection` holds the frame parameter fixed between
   the two evaluations. The pointwise difference bound for a pure tensor
   gains the packet's \(L^2\) norm after integration. The class of sections
   satisfying such a local bound is a submodule, so it contains the
   represented algebraic span.
3. `SliceDirectPlotBoundBaire` proves the general operator argument. The
   closed sets of vectors with bound \(m\) on the ball of radius \(1/(n+1)\)
   cover the Hilbert space. One contains a closed ball of positive radius
   \(\epsilon\) around some vector \(u\). Subtract the estimates on
   \(u+\epsilon v\) and \(u\) for each unit \(v\), giving operator constant
   \(2m/\epsilon\).
4. `SliceDirectPlotBound` combines the estimates. Neither a derivative
   of the history labeling nor a prior continuity assumption on \(A\) is
   used. The result is local to each good plot and gives no uniform
   control as the plot leaves the common patch.
