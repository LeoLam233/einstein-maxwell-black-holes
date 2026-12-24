import C30RSeatEndsTheActualPositiveGravityGaussianPacketRecordsItsOwnFullRindlerFieldModelInTheVeryExteriorClockAndZeroSectionWhichEnterTheGlobalStationaryProduct
import C30RSeatEndsTheSingleExtremeTerminalClockPacketCarriesTheSamePositiveSolenoidalDensityTheSameActualCorotationAndTheSameOriginalMetricAndFaradayJetsAsItsPhysicalZeroSectionR2
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On the given old counted label, either the normalized ordinary Gaussian
exponential at sign `up` supplies the actual zero frame and all-order fields
in the indicated type, or the nondegenerate two-axis metric lives on the
original attained range or on the original partially missing angle.  Both
the scalar clock and its zero event function are already fixed. -/
def OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (time:M→ℝ)(zeroCut:ℝ→↥c.val→M):Prop:=
 (∃(up:Bool)(_ :∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus)
   (T:ℝ)(_ :0<T)(_ :∀p∈c.val,P T p=p)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)(κ:ℝ)
   (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z)),
   let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
   ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ ∧
   (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩) ∧
   ((κ=0 ∧ OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut R c D up ch J time zeroCut) ∨
    (0<κ ∧ OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c e up κ T ch J time zeroCut))) ∨
 ((¬∃up:Bool,∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus) ∧
  ∃(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
   ((∃contained:c.val⊆U,let φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,contained y.property⟩
      IsOpenEmbedding φ ∧ OriginalAttainedMarkedPhysicalCountingSource R c φ B D ∧
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P (fun y:↥c.val=>(⟨φ y,mem_range_self y⟩:Set.range φ)) time zeroCut) ∨
    ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P (id:↥c.val→↥c.val) time zeroCut)))
end
end EMClassification.C30RSeatEnds
