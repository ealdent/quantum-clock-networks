# SPDX-License-Identifier: Apache-2.0
"""Proof dependencies required by Paper V in either source layout."""

NS = "SignalRead.GMT."
EXT = "SignalRead.Extension."


def check_links(links, proofs, extension=True, *, sharp=False):
    def dependencies(name, namespace=NS):
        todo, used = [namespace + name], set()
        while todo:
            key = todo.pop()
            if key not in links:
                raise SystemExit(f"Unindexed proof reference: {key}")
            new = links[key] - used
            used.update(new)
            todo.extend(new)
        return used

    # A biconditional inferred just from two unconditional proofs would
    # not certify the requested reductions. Check the actual proof graph.
    chain = dependencies("finiteGraphDuality")
    for step in ("graphToNormalized", "normalizedToGraph", "normalizedToEntropy",
                 "entropyToNormalized", "entropyToOptimum", "optimumToEntropy",
                 "represent", "representFactor", "factorMix", "crossNormAny", "crossNorm", "normScale",
                 "toWeights", "fromWeights", "stateCoordinates", "attainmentIffFormula"):
        if NS + step not in chain:
            raise SystemExit(f"Missing reduction: {step}")
    canonical = dependencies("canonicalFactor")
    if not {NS + "factorMix", NS + "normScale"} <= canonical:
        raise SystemExit("Missing canonical ensemble construction")
    if chain & {NS + "attained", "SignalRead.optimum", "SignalRead.closed_bound",
                "SignalRead.Ensemble.mixed_bound"}:
        raise SystemExit("Conditional proof uses an unconditional mixed optimum or bound")
    if "SignalRead.optimum" not in dependencies("finiteTraceBound"):
        raise SystemExit("Missing independent proof of the trace bound")
    print(f"PASS: {sum(k.startswith(NS) for k in proofs)} Appendix A theorems, "
          f"{len(proofs)} including dependencies. All six reductions linked.")
    for key in ("graphIffState", "stateIffEntropy", "entropyIffOptimum",
                "finiteGraphDuality", "finiteTraceBound"):
        print(NS + key, proofs[NS + key])
    if extension:
        for root, steps in {
            "scalarTangentIff": ("tangentTight",),
            "deficiency": ("gibbsRemainder", "supportPartition", "supportGap", "priceGap"),
            "goldenThompson": ("goldenGap", "dyadicBounds", "productLimit"),
            "goldenTraceIff": ("goldenEquality", "goldenGap", "splitDifference", "splitLimit",
                               "splitDecreases", "commuteFromExp"),
            "goldenBound": ("goldenEnergy", "goldenChain", "cutSame", "cutPreserves",
                            "weightedTrace", "goldenThompson"),
            "goldenDeficiency": ("goldenBound", "goldenShortfall", "gibbsRemainder",
                                 "priceGap", "goldenGap"),
            "goldenOptimal": ("goldenTight", "goldenContact", "goldenEquality",
                              "weightedCommutation", "weightedProduct"),
            "goldenLogEdges": (),
            "goldenActive": ("goldenFrames", "Route.returns", "Route.transported", "liveIdem"),
            "goldenRank": ("goldenOptimal", "compressedRank", "sumLive"),
            "goldenRigidity": ("goldenNecessary", "goldenFrames", "goldenOptimal",
                               "goldenEdges", "goldenGauge", "Route.agree", "Route.returns",
                               "Route.saturatedPowers", "Route.transported", "Route.power",
                               "Route.heat", "goldenRank", "copiesIffTensor", "activeComponent",
                               "sufficient"),
            "polarEdges": (),
            "omegaFormula": (),
            "rigidity": ("necessary", "sufficient", "gibbsEquality", "Walk.saturated",
                         "copiesIffTensor", "activeComponent", "rankRequirement"),
            "separableOptimum": ("compression", "tendstoRelative", "flaggedLimit",
                                 "overlapTransfer", "liftFeasible", "countableUpper", "enlarge"),
            "separableReplacement": ("replacement", "overlapLe", "informationEq"),
            "traceRoot_rebase": ("traceRootSeries", "traceTransfer"),
            "regTraceSeries": ("traceSwap",),
            "logTraceLimit": ("correctedLimit", "shiftedLe", "shiftedTendsto", "shiftMono",
                              "weightedLimit", "normLimit", "errorLimit", "errorVanish"),
            "logChi_rebase": ("logChiLimit",),
            "logOptimum": ("operatorOptimum", "logTraceLimit", "traceKernel", "polarFactor",
                           "traceSwap", "sectionSup", "relativeLower", "contraction", "embedRoot"),
            "logReplacement": ("operatorReplacement", "logTraceLimit", "traceKernel", "chiEq",
                               "separableReplacement"),
            "exactPairs": ("planMax", "necessary", "optimalFidelity"),
            "allPairs": ("exactPairs", "certify"),
            "pathOptimum": ("pathCut", "sparseLogUnique"),
            "rankMaximum": ("thinGram", "rankIff"),
            "rankGap": ("rankTwoBound", "detOrder"),
            "pathForced": ("twoSpectrum",),
            "pathThree": ("arcValue",),
            "completeOptimal": ("completeFunctional", "certify"),
            "completeGrowth": ("completeSpectrum",),
            "transitiveOptimum": ("thermalLog", "certify", "TransitiveGraph.edge"),
            "TransitiveGraph.parameter": ("TransitiveGraph.limit", "TransitiveGraph.increasing"),
            "TransitiveGraph.derivative": ("logZderiv",),
            "sharpDual": ("thermalValue",),
            "cycleOptimal": ("fourHeat", "cycleThermal", "tanhChoose", "certify"),
            "threeClass": ("independentPD", "gramStrict", "signedReduction", "signChanges",
                           "phaseChange", "varyTriple", "detOrder", "productOrder"),
            "pathPrescribed": ("pathThree", "pathOptimum", "exactPairs"),
            "cyclePrescribed": ("cycleOptimal", "exactPairs"),
            "tableSpectra": ("uniformRow",),
            "tableEntropy": (),
            "cyclePurities": (),
            "capacities": ("sameCapacityData", "entropyFromGram"),
        }.items():
            missing = {EXT + name for name in steps} - dependencies(root, EXT)
            if missing:
                raise SystemExit(f"Missing steps for {root}: {missing}")
            print(EXT + root, proofs[EXT + root])
        # Both routes share the scalar, block and isometry results. Check
        # that the Golden--Thompson path never invokes the measured bound.
        measured = {"SignalRead.gibbs", "SignalRead.measured", "SignalRead.optimum",
                    "SignalRead.Ensemble.mixed_bound", EXT + "supportPartition",
                    EXT + "gibbsEquality", EXT + "optimalBlocks", EXT + "necessary",
                    EXT + "rigidity", EXT + "deficiency"}
        if missing := measured - proofs.keys():
            raise SystemExit(f"Unknown measurement dependency: {sorted(missing)}")
        for root in ("goldenBound", "goldenDeficiency", "goldenActive", "goldenRigidity"):
            shortcuts = measured & dependencies(root, EXT)
            if shortcuts:
                raise SystemExit(f"{root} used the measurement route: {sorted(shortcuts)}")
        print("PASS: Golden--Thompson bound, deficiency and rigidity independent of the measured bound.")
        print(f"PASS: {sum(k.startswith(EXT) for k in proofs)} extension theorems. "
              "Operator, equality, classification, graph, rank and example proofs linked.")
    if sharp:
        prefix = "SignalRead.Sharp."
        direct = ("polarObservable", "momentEntropyBasis", "expQuadratic",
                  "momentExp", "blockEigenvalue")
        variance = ("polarVariance", "varianceMeasure", "varianceEntropyBasis",
                    "slopeSumIntegral", "binarySlopeFormula", "binaryIntegral", "mixtureVariance",
                    "varianceTest", "varianceSlope", "varianceIntegral", "binaryCost")
        forbidden = {"SignalRead.closed_bound", "SignalRead.optimum",
                     "SignalRead.Ensemble.mixed_bound", NS + "finiteTraceBound"}
        forbidden.update(prefix + name for name in (
            "dominatingGram", "blockReduction", "informationBound", "dephasingBound",
            "projectionEntropy"))
        exponential = {"SignalRead.gibbs"} | {prefix + name for name in (
            "momentEntropyBasis", "expQuadratic", "momentExp", "directInformation",
            "directDephasing")}
        if missing := (forbidden | exponential) - proofs.keys():
            raise SystemExit(f"Unknown graph dependency: {sorted(missing)}")
        for root, steps in {
            "weightedVariational": ("exactLevel", "dominatingGram", "realizeNonnegative",
                                    "programCompact"),
            "conditionalMaximum": ("conditionalBound", "conditionalWitness", "curveInverse",
                                   "priorLimit", "dominatingGram", "projectionEntropy",
                                   "completeCurve"),
            "dephasingBound": ("blockReduction", "limitBlocks", "padBlocks",
                               "projectionEntropy", "positiveBlocks"),
            "dephasingWitness": ("blockRealize", "completeCurve"),
            "directInformation": (*direct, "signalTest", "priorLimit"),
            "directDephasing": (*direct, "pinchedBasis", "padBlocks"),
            "varianceInformation": (*variance, "signalTest", "priorLimit"),
            "varianceDephasing": (*variance, "pinchedBasis", "padBlocks"),
            "weightedViaGMT": ("weightedGramViaGMT", "weightedSeparation", "scoreRegionConvex",
                               "scoreRegionClosed", "weightedHalfspace", "weightedLogBound",
                               "supportMaximum", "supportTrace", "supportPrice", "programCompact",
                               "exactLevel", "realizeNonnegative"),
            "weightedViaSeparation": ("weightedViaGMT",),
        }.items():
            used = dependencies(root, prefix)
            if missing := {prefix + name for name in steps} - used:
                raise SystemExit(f"Missing steps for {root}: {sorted(missing)}")
            if root.startswith("direct"):
                if "SignalRead.gibbs" not in used:
                    raise SystemExit(f"Missing Gibbs bound for {root}")
                if shortcuts := forbidden & used:
                    raise SystemExit(f"{root} used the graph route: {sorted(shortcuts)}")
            if root.startswith("variance"):
                if not {"SignalRead.measured", "SignalRead.support"} <= used:
                    raise SystemExit(f"Missing measurement or support bound for {root}")
                if shortcuts := (forbidden | exponential) & used:
                    raise SystemExit(f"{root} used the graph or exponential route: {sorted(shortcuts)}")
            if root == "weightedViaGMT":
                required = {NS + n for n in ("toWeights", "graphToNormalized", "normalizedToEntropy")}
                if missing := required - used:
                    raise SystemExit(f"Missing graph reduction: {sorted(missing)}")
                if shortcuts := (forbidden | {prefix + "weightedVariational", NS + "attained"}) & used:
                    raise SystemExit(f"Conditional separation used an optimum: {sorted(shortcuts)}")
            if root == "weightedViaSeparation":
                if not {NS + "finiteTraceBound", "SignalRead.optimum"} <= used:
                    raise SystemExit("Unconditional separation missing the local trace proof")
            print(prefix + root, proofs[prefix + root])
        print(f"PASS: {sum(k.startswith(prefix) for k in proofs)} sharp theorems. "
              "Weighted optimum, both sharp curves and witnesses linked. "
              "Exponential and variance proofs bypass the graph optimum. "
              "Separation uses the optimum only to supply the graph trace bound.")
