import C30RSeatEndsEveryTrueRetainedMaterialPowerReaderAlreadyGivesTheSignedScalarCurvatureForTheActualUnmodifiedSpatialOrbitOnEveryChartOfBothFilledPagesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}{I:Type uI}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
open Tod3.StationaryTransform

/-- The original solver chart and the actual two-page orbit height at each retained point. All five conclusions use one selected signed fill and one radial profile. -/
def EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(b pwr:ℝ)(extreme:Bool):Prop:=
 ∃δ>0,∀(K:Set Q)(d:Q→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω)
 (R:C30RTod5ActualSameTruncationShellRoster A L I){Spar:Set ℝ}
 (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R Spar)
 (oldDefault:Bool×Q)(terminal:Σ i,Y i)(x:K)(page:Bool)(qe:x.val∈(e i).source)
 (side:x∈R.side i)(after:R.hi i<d x.val)
 (small:Real.exp (-((e i) x.val).1)<δ)(h:ℝ→ℝ)(ρ lo hi cst:ℝ)
 (wait:Real.exp (-((e i) x.val).1)-ρ∈Ioo lo hi)(hs:ContDiffAt ℝ 2 h (Real.exp (-((e i) x.val).1)-ρ))
 (same:EqOn h (fun y=>cst+(if extreme then b else -b)*(ρ+y)^(if extreme then -pwr else pwr)) (Ioo lo hi))
 (j:C30RTod5SignedFillIndex H (Σ i,Y i)),
 let pt:=actualFillingDoubleIncl (fun y:K=>d y.val) page x
 pt∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt book oldDefault terminal (e i) h ρ pt j
end
end EMClassification.C30RSeatEnds
