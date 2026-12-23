"""Rebuild and kernel-check the all-order proofs in a new directory."""
import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parent / "cyclic-u4"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PFR = "7d6404b79b11b1a89dd1b6f997a10b14c208c4ed"
PACKAGES = "batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def prepare_pfr(archive_path, dest):
    with tarfile.open(archive_path, "r:gz") as archive:
        for line in (LIBRARY / "weak-pfr.txt").read_text().splitlines():
            digest, name = line.split("  ", 1)
            entry = archive.getmember(f"pfr-{PFR}/{name}")
            if not entry.isfile():
                raise ValueError(name)
            data = archive.extractfile(entry).read()
            if name == "PFR/WeakPFR.lean":
                # Give the measures explicitly, as in the later upstream version.
                default = b" := by volume_tac"
                if data.count(default) != 4:
                    raise ValueError("Unexpected measure binders")
                data = data.replace(default, b"")
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Source hash mismatch for {name}")
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def dependencies(dest, roots):
    graph = {}
    def visit(module):
        if module in graph or module.startswith(("Mathlib.", "Lean.", "Batteries.", "Aesop.")):
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", module):
            raise ValueError(module)
        rel = Path(module.replace(".", "/") + ".lean")
        if not module.startswith("PFR."):
            if module.startswith("Orders"):
                source = HERE
            elif module.startswith("Sharp"):
                source = HERE.parent / "cyclic-sharp"
            elif module.startswith("U3"):
                source = HERE.parent / "cyclic-u3"
            else:
                source = LIBRARY
            shutil.copyfile(source / rel, dest / rel)
        names = re.findall(r"^(?:(?:public|private|meta) )*import\s+(\S+)", (dest / rel).read_text(), re.M)
        graph[module] = []
        for name in names:
            visit(name)
            if name in graph:
                graph[module].append(name)
    for root in roots:
        visit(root)
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Pinned Mathlib checkout with compiled dependencies")
    parser.add_argument("output", type=Path, help="New directory for all build products")
    parser.add_argument("--pfr", type=Path, required=True, help="Pinned teorth/pfr source tarball")
    parser.add_argument("--jobs", type=int, default=2, help="Number of concurrent modules")
    args = parser.parse_args()
    mathlib, out = args.mathlib.resolve(), args.output.resolve()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit(version)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() != MATHLIB:
        raise SystemExit("Unexpected Mathlib revision")
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean, checker = sysroot / "bin/lean", sysroot / "bin/leanchecker"
    packages = [mathlib] + [mathlib / ".lake/packages" / name for name in PACKAGES]
    paths = [out] + [p / ".lake/build/lib/lean" for p in packages]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_SYSROOT=str(sysroot),
               LEAN_NUM_THREADS="2")
    out.mkdir()
    roots = ["OrdersAll", "OrdersLowerExact", "OrdersCyclic", "OrdersDescentCompact", "OrdersNearRank", "OrdersPaper", "OrdersCoefficientsCompanionOn", "OrdersLowerCompanionPaper", "OrdersMalcevTraditional", "OrdersLowerCompanionRadix", "OrdersNearFourModuli", "OrdersNearFour", "OrdersIntervals", "OrdersExactFourCore", "OrdersExactFour", "OrdersFlagScale", "OrdersRelativePacket", "OrdersJointFive", "OrdersPinCover", "OrdersPinJoint", "OrdersResponsePrice", "OrdersDilation", "OrdersResponsePrepare", "OrdersGeneratorBox", "OrdersMenuPlane", "OrdersStarResponse", "OrdersNominationDifferences", "OrdersHistoricalReference", "OrdersHistoricalRate", "OrdersPrivateOffer", "OrdersOrientedAll", "OrdersChoiceFifth", "OrdersClockReturn", "OrdersPool", "OrdersCommonLeaves", "OrdersActivationCount", "OrdersActivationScale", "OrdersRectifyUse", "OrdersRectifyAlgebra", "OrdersCatalogueRestriction", "OrdersChartAny", "OrdersChartUniform", "OrdersRectifyInterpolation", "OrdersChartRate", "OrdersPlaneReal", "OrdersChartCoefficients", "OrdersChartLater", "OrdersPlaneComparison", "OrdersScaleExact", "OrdersScaleAssembly", "OrdersScaleCosts", "OrdersPlaneSeparate", "OrdersDecodeReturn", "OrdersPlaneIdentity", "OrdersPlaneFifth", "OrdersPlaneUniformFifth", "OrdersCapacityPrice", "OrdersCapacityFibre", "OrdersCapacityOld", "OrdersAlignReal2", "OrdersAlignReal1", "OrdersAlignReal0", "OrdersAlignPrepare", "OrdersCore", "OrdersPackFifth", "OrdersGateCorrect", "OrdersGateScalar", "OrdersPadApply", "OrdersFoldFifth", "OrdersWallFormal", "OrdersInRangeChart", "OrdersTripleSlopeFifth", "OrdersContrastNew", "OrdersContrastEvaluate", "OrdersMarkFit", "OrdersBothStep", "OrdersPreserveTogether", "OrdersTrimSlopeRound", "OrdersRemoveFifth", "OrdersResidueFifth", "OrdersCornerWordFifth", "OrdersWordRankAbsolute", "OrdersWindowFifth", "OrdersGainFifth", "OrdersTotalFifth", "OrdersSpreadTables", "OrdersWalkBoundOne", "OrdersWidePrivate", "OrdersStackPair", "OrdersReplicasPair", "OrdersClockReadInteger", "OrdersClockCodeScale", "OrdersClockTestUse", "OrdersMeetPair", "OrdersStencilRows", "OrdersReturnTwoFinal", "OrdersRelayVector", "OrdersBatchFirst", "OrdersCoherentSecond", "OrdersCommonTestTests", "OrdersGroupsModel", "OrdersHeightsSelection", "OrdersPairVectorBox", "OrdersBottomAxesCompare", "OrdersFixedWordsPayment", "OrdersWordQueriesPrepare", "OrdersMixedWordsValid", "OrdersMixedConcatNames", "OrdersMixedClosureBuild", "OrdersMixedGuideRectangle", "OrdersMixedGateQuad", "OrdersMixedHeightsExtend", "OrdersMixedProjectRanks", "OrdersMixedRestoreUnpack", "OrdersMixedReturnFinal", "OrdersTripletBoard", "OrdersTripletReadGroup", "OrdersTripletKeysPayment", "OrdersTripletViewScale", "OrdersTripletLocal", "OrdersTripletPrefixSpace", "OrdersTripletDataChoose", "OrdersTripletChartFreeze", "OrdersTripletAxisSide", "OrdersTripletBaseHeight", "OrdersTripletSplitActive", "OrdersTripletBillsActual", "OrdersTripletSumTest", "OrdersTripletOldStack", "OrdersTripletFiberValue", "OrdersTripletLeafBounds", "OrdersTripletPromoteMetric", "OrdersTripletExtendTransfer", "OrdersTripletJointTransfer", "OrdersTripletLastFreeze", "OrdersTripletGlueExtend", "OrdersTripletCloseThree", "OrdersMeetChainThree", "OrdersMeetChainWidth", "OrdersMeetChainFifth", "OrdersScaledPairRestrict", "OrdersScaledPeriodChart", "OrdersScaledGlobalRows", "OrdersScaledPrivateWord", "OrdersNoiseRelativeIterate", "OrdersNoiseInputSeed", "OrdersNoiseTestSums", "OrdersNoiseFoldWidth", "OrdersNoiseShiftReach", "OrdersNoiseRadiusError", "OrdersNoiseSumRelations", "OrdersNoiseTestMask", "OrdersNoisePullSubgroup", "OrdersNoiseBoundPoints", "OrdersNoiseScaleTypical", "OrdersNoiseFreeList", "OrdersCoupledRecover", "OrdersCoupledOrder", "OrdersCoupledRank", "OrdersCoupledCompress", "OrdersCoupledIntersection", "OrdersScaledTestTotals", "OrdersScaledRowsFreeze", "OrdersScaledClockStack", "OrdersScaledWordPartner", "OrdersScaledCompareProduct", "OrdersScaledFirstUniform", "OrdersScaledSourceChosen", "OrdersScaledRawJoin", "OrdersScaledTripleFibre", "OrdersScaledSixAbsolute", "OrdersScaledShiftMove", "OrdersScaledReplicaCombine", "OrdersScaledPassAll", "OrdersScaledFixRun", "OrdersScaledNextTest", "OrdersScaledFullParameters", "OrdersScaledBothSizes", "OrdersScaledGridPrepare", "OrdersMetricWordJoint", "OrdersMetricWordLeg", "OrdersMetricWordLaw", "OrdersMetricWordSurface", "OrdersMetricWordTriples", "OrdersMetricGapCut", "OrdersMetricExtendRead", "OrdersMetricLiftDivide", "OrdersMetricLiftScale", "OrdersMetricLiftDifference", "OrdersMetricLiftResult", "OrdersMetricRestorePair", "OrdersMetricPairSubstitute", "OrdersMetricPairPoint", "OrdersMetricPairOn", "OrdersMetricReturnRecover", "OrdersMetricReadSurface", "OrdersMetricPairComplete", "OrdersMetricPairScaled", "OrdersMetricPairBundle", "OrdersMetricReturnInteger", "OrdersMetricReturnUse", "OrdersMetricFifthPairs", "OrdersMetricReturnClear", "OrdersMetricReturnUndo", "OrdersMetricReturnOne", "OrdersMetricReturnDecode", "OrdersMetricReturnFull", "OrdersMetricFifthReadout", "OrdersMetricFifthBounds", "OrdersReturnLayerNew", "OrdersReturnLayerTable", "OrdersReturnLayerCoarse", "OrdersReturnLayerSheet", "OrdersReturnLayerIdentity", "OrdersReturnLayerExpose", "OrdersReturnLayerTransfer", "OrdersReturnLayerCharge", "OrdersReturnLayerFixed", "OrdersReturnLayerFifth", "OrdersRecloseTransfer", "OrdersRecloseCorrection", "OrdersRecloseOrdinary", "OrdersRecloseResidue", "OrdersRecloseShadows", "OrdersReclosePrepared", "OrdersRecloseDiscrepancy", "OrdersReclosePower", "OrdersRecloseReselect", "OrdersRecloseTests", "OrdersRecloseAngle", "OrdersRecloseKernel", "OrdersRecloseSelection", "OrdersRecloseDetect", "OrdersRecloseJoint", "OrdersRecloseGuard", "OrdersRecloseCover", "OrdersRecloseExtension", "OrdersRecloseSimultaneous", "OrdersRecloseOffsets", "OrdersRecloseFiber", "OrdersRecloseExceptions", "OrdersRecloseTrim", "OrdersRecloseGood", "OrdersTensorRead", "OrdersTensorBound", "OrdersTensorRealized", "OrdersTensorPure", "OrdersTensorAngle", "OrdersTensorAction", "OrdersTensorWeights", "OrdersTensorChanged", "OrdersTensorPass", "OrdersTensorCorrect", "OrdersTensorOriginals", "OrdersTensorTurns", "OrdersTensorBoth", "OrdersTensorTrim", "OrdersTensorProjected", "OrdersTensorReclose", "OrdersTensorFifth", "OrdersArbitrarySheet", "OrdersFractionRead", "OrdersFractionAlphabet", "OrdersFractionLine", "OrdersFractionLift", "OrdersFractionFreeze", "OrdersTallScale", "OrdersTallHalve", "OrdersTallRechart", "OrdersTallCover", "OrdersTallSlope", "OrdersTallAxisStep", "OrdersTallResolve", "OrdersTallWidths", "OrdersFractionNormalize", "OrdersFractionDecode", "OrdersFractionJoint", "OrdersFractionRetain", "OrdersFractionPositions", "OrdersFractionFloors", "OrdersFractionSelection", "OrdersFractionJoin", "OrdersFractionHereditary", "OrdersFractionCompress", "OrdersFractionRestore", "OrdersFractionFifth", "OrdersFractionSubstitute", "OrdersPolarDiagonal", "OrdersPolarSubstitution", "OrdersPolarOpened", "OrdersPolarMeasured", "OrdersPolarMean", "OrdersPolarTransfer", "OrdersPolarSource", "OrdersPolarDiagonalTriple", "OrdersPolarActual", "OrdersPolarFifth", "OrdersPolarSigned", "OrdersPolarWordBounds", "OrdersPolarTable", "OrdersPolarGenuine", "OrdersPolarSupports", "OrdersPolarSmall", "OrdersPolarInvariant", "OrdersPolarCross", "OrdersPolarRescale", "OrdersPolarDependence", "OrdersPolarMoving", "OrdersPolarAngleProduct", "OrdersPolarIntegerProduct", "OrdersPolarTotalSides", "OrdersPolarTriaffine", "OrdersPolarCommon", "OrdersPolarOrdinary", "OrdersPolarOrdinaryBase", "OrdersPolarLower", "OrdersPolarArray", "OrdersPolarSweep", "OrdersPolarLinearChoice", "OrdersArityReselect", "OrdersArityTransfer", "OrdersArityInduction", "OrdersArityIntegrated", "OrdersArityCriterion", "OrdersThreeModel", "OrdersThreeHeights", "OrdersThreeCombined", "OrdersArityWitness", "OrdersArityHits", "OrdersArityAccuracyReport", "OrdersAritySparsePower", "OrdersAritySparseAtom", "OrdersAritySparseGain", "OrdersArityRemove", "OrdersAritySignedClean", "OrdersAritySparseClean", "OrdersArityPrivateTest", "OrdersArityInitial", "OrdersCrossingAverage", "OrdersCrossingFourth", "OrdersCrossingEighth", "OrdersCrossingTensor", "OrdersCrossingPlaneBound", "OrdersCrossingDifference", "OrdersCrossingJoint", "OrdersCrossingParameters", "OrdersCrossingOriginal", "OrdersCrossingHitWeight", "OrdersCrossingPublic", "OrdersCrossingOrthogonal", "OrdersCrossingBandSize", "OrdersCrossingIsolation", "OrdersCrossingWitness", "OrdersCrossingCommon", "OrdersCrossingGain", "OrdersCrossingEmpirical", "OrdersCrossingSeeds", "OrdersCrossingIntegrated", "OrdersCrossingUpdate", "OrdersCrossingNextRows", "OrdersCrossingExchange", "OrdersCrossingMove", "OrdersCrossingLengths", "OrdersCrossingDyadic", "OrdersCrossingShareChange", "OrdersCrossingCombineChange", "OrdersCrossingScoreChange", "OrdersCrossingColumnChange", "OrdersCrossingEntries", "OrdersCrossingRequests", "OrdersCrossingTracks", "OrdersCrossingPropagate", "OrdersCrossingEliminate", "OrdersCrossingPrivateIndex", "OrdersCrossingSelected", "OrdersCrossingSensitivity", "OrdersCrossingPublicRate", "OrdersCrossingShared", "OrdersCrossingOffer", "OrdersCrossingCombined", "OrdersCrossingCornerChange", "OrdersCrossingVertexTable", "OrdersCrossingRawSignal", "OrdersCrossingAlong", "OrdersCrossingCallBox", "OrdersCrossingAllCalls", "OrdersCrossingVertexLines", "OrdersCrossingArrayOrbit", "OrdersCrossingRadixBox", "OrdersCrossingDigitArrays", "OrdersArrayLiftProfile", "OrdersArrayLiftIndexCount", "OrdersArrayLiftProduct", "OrdersArrayLiftCoordinate", "OrdersArrayLiftRebuild", "OrdersArrayLiftFiltered", "OrdersArrayLiftCommutator", "OrdersArrayLiftLevel", "OrdersArrayLiftRaw", "OrdersArrayLiftLookup", "OrdersSeedBand", "OrdersSeedReal", "OrdersSeedPrime", "OrdersPlacementStability", "OrdersPlacementClocks", "OrdersPlacementGuard", "OrdersEndpointLoss", "OrdersEndpointCriterion", "OrdersHeightSelected", "OrdersHeightCubic", "OrdersHeightSpan", "OrdersHeightDifferences", "OrdersHeightProduct", "OrdersHeightPacking", "OrdersArrayLiftConvolution", "OrdersArrayLiftSubstitute", "OrdersArrayLiftTransport", "OrdersArrayLiftIntegerLaw", "OrdersArrayLiftHeight", "OrdersSeedFinite", "OrdersArrayLiftHom", "OrdersArrayLiftSampleDistance", "OrdersArrayLiftReduce", "OrdersArrayLiftOrigin", "OrdersArrayLiftJoint", "OrdersArrayLiftGauge", "OrdersArrayLiftRecovery", "OrdersArrayLiftSwap", "OrdersArrayLiftGenerator", "OrdersArrayLiftReadSite", "OrdersArrayLiftBox", "OrdersArrayLiftMetricCurve", "OrdersArrayLiftBoxRate", "OrdersArrayLiftSiteRate", "OrdersArrayLiftBundle", "OrdersShearCount", "OrdersShearShift", "OrdersShearProper", "OrdersShearDifference", "OrdersShearLattice", "OrdersShearHigher", "OrdersShearProfile", "OrdersShearTransport", "OrdersShearAxisLaw", "OrdersShearSingle", "OrdersShearCommutator", "OrdersShearEntryWeight", "OrdersShearRaw", "OrdersShearRealization", "OrdersShearOrderedLaw", "OrdersShearPoint", "OrdersShearConstant", "OrdersShearMove", "OrdersShearEndpoint", "OrdersShearRemainder", "OrdersShearGuard", "OrdersShearRepeat", "OrdersShearPairCost", "OrdersShearPairRepeat", "OrdersShearForms", "OrdersShearCombined", "OrdersShearCombinedLaw", "OrdersShearTop", "OrdersShearJointMap", "OrdersShearOrbit", "OrdersShearDecoder", "OrdersShearPriced", "OrdersShearAffine", "OrdersShearSigned", "OrdersRebaseCenter", "OrdersRebaseAdditive", "OrdersRebaseDisplacement", "OrdersRebaseTaper", "OrdersRebaseGuard", "OrdersRebaseForms", "OrdersRebaseBlock", "OrdersRebaseBlockClass", "OrdersRebaseRetain", "OrdersRebaseEvery", "OrdersRebaseWindowTaper", "OrdersRebaseLow", "OrdersRebasePackedRows", "OrdersRebasePackedGuard", "OrdersRebaseFullPair", "OrdersRebaseRepresentativePowers", "OrdersRebaseJointRate", "OrdersRebaseTriplePowers", "OrdersRebaseTripleRead", "OrdersRebaseTriplePairing", "OrdersRebaseJointEndpoint", "OrdersRadixTransport", "OrdersRadixEncoding", "OrdersRadixPackedNorm", "OrdersRadixHighPhase", "OrdersRadixSplit", "OrdersRadixGridMoment", "OrdersRadixPairCoefficient", "OrdersRadixPairHit", "OrdersRadixHighPeriod", "OrdersRadixMeasurePair", "OrdersRadixCommonProgression", "OrdersRadixJointProbes", "OrdersRadixProbeChange", "OrdersRadixProbeAccuracy", "OrdersRadixPhasePair", "OrdersRadixLabelBudget", "OrdersRadixTestedCompare", "OrdersRadixTurnError", "OrdersRadixRecoverMeasured", "OrdersRadixRoundPacking", "OrdersRadixPreserveRows", "OrdersRadixCalibrate", "OrdersRadixCalibratePair", "OrdersRadixNarrowSupport", "OrdersRadixArbitraryPairs", "OrdersRadixReturnTriples", "OrdersRadixPrepare", "OrdersRadixMeasureSequence", "OrdersRadixCommonPrime", "OrdersRadixTestMeasurements", "OrdersRadixCompareReadings", "OrdersRadixSuccessfulEvent", "OrdersRadixNamePricing", "OrdersRadixChainLaw", "OrdersRadixReadRows", "OrdersArrayLiftIntegerConjugate", "OrdersArrayLiftIntegerGauge", "OrdersArrayLiftInCoordinates", "OrdersArrayLiftConjugationReturn", "OrdersArrayLiftConjugateMetric", "OrdersArrayLiftModelLaw", "OrdersArrayLiftPeriodic", "OrdersArrayLiftObservationDecoder", "OrdersArrayLiftSamplePower", "OrdersArrayLiftShiftedOrbit", "OrdersArrayLiftIntegerWord", "OrdersArrayLiftShiftVisit", "OrdersArrayLiftPlacedVisit", "OrdersArrayLiftTrialList", "OrdersArrayLiftScaledVisit", "OrdersRadixTrialMode", "OrdersRadixBlockSamples", "OrdersRadixBlocksClose", "OrdersRadixBlockProfile", "OrdersRadixReadNear", "OrdersRadixLowKernel", "OrdersRadixPairGrade", "OrdersRadixPairWrap", "OrdersRadixAddPair", "OrdersRadixMeasuredFamily", "OrdersRadixReadFamily", "OrdersRadixFamilyCurve", "OrdersRadixCurveRows", "OrdersRadixLivePair", "OrdersRadixPeriodicSlope", "OrdersRadixPeriodicFamily", "OrdersRadixPeriodicRows", "OrdersRadixOffsetRows", "OrdersRadixGroupDigits", "OrdersRadixProgressionRows", "OrdersRadixClockLaws", "OrdersRadixClockProjection", "OrdersRadixPackedLaws", "OrdersRadixPackedNear", "OrdersRadixWideTest", "OrdersRadixReadAll", "OrdersRadixRowSplit", "OrdersRadixRowAction", "OrdersRadixRowCongruence", "OrdersRadixSeamCount", "OrdersRadixClearEvent", "OrdersRadixClearRows", "OrdersRadixSelectRows", "OrdersRadixDigitTests", "OrdersRadixRootScalar", "OrdersRadixCarrySize", "OrdersRadixCarryBudget", "OrdersRadixTagExpansion", "OrdersRadixVectorExpr"]
    prepare_pfr(args.pfr, out)
    modules = (HERE / "modules.txt").read_text().split()
    graph = dependencies(out, modules)
    if set(modules) != {p.stem for p in HERE.glob("*.lean")} or set(modules) != {m for m in graph if m.startswith("Orders")}:
        raise ValueError("Module list does not match project sources")
    print(version, len(graph), "modules", flush=True)

    def run(command, log):
        subprocess.run(command, env=env, cwd=out, stdout=log, stderr=subprocess.STDOUT, check=True)

    def verify(module):
        file = module.replace(".", "/")
        path = out / (module + ".log")
        try:
            with path.open("w") as log:
                run([lean, "-j2", "-DwarningAsError=true", "-o", file + ".olean", file + ".lean"], log)
                run([checker, "-v", module], log)
        except subprocess.CalledProcessError:
            print(path.read_text()[-4000:], flush=True)
            raise
        text = path.read_text()
        if f"replaying {module}" not in text or re.search("sorryAx|error:|warning:", text):
            raise ValueError(path)
        reports = re.findall(r"depends on axioms: \[(.*?)\]", text, re.S)
        if any({name.strip() for name in names.split(",")} - AXIOMS for names in reports):
            raise ValueError(path)
        return len(reports)

    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    count, completed, pending = 0, 0, {}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while order.is_active():
            for name in order.get_ready():
                pending[executor.submit(verify, name)] = name
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                count += task.result()
                order.done(pending.pop(task))
                completed += 1
                if completed % 25 == 0:
                    print(completed, "modules checked", flush=True)
    print(completed, "modules checked,", count, "axiom reports", flush=True)
    for name in roots:
        print((out / (name + ".log")).read_text(), flush=True)
        with (out / (name + ".fresh")).open("w") as log:
            run([checker, "-v", "--fresh", name], log)
        print("Fresh kernel replay passed for", name, flush=True)


if __name__ == "__main__":
    main()
