import C30RSeatEndsTheSamePurePhysicalReferenceUsesItsOwnTrueAngularAreaAndFourDimensionalSpacetimeForASingleDifferentiableHeightAndItsContinuousStationarySlopeOnOneUniformStrip
import C30RSeatEndsTheSignedReceivingTestReadsTheSmoothZeroClockProjectionOfTheActualMaterialTubeInEveryOneOfItsRegisteredMovingAngleCharts
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Read a ray differential using the actual material clock: the sign is
attached to the zero-time material parametrization, not the angular recut.
The entered angle charts can differ.  Only a germ of the same physical clock
line is compared, so no differentiability of a global angular re-cut is used. -/
theorem the_actual_finite_old_conormal_keeps_its_strict_physical_time_column_in_every_written_frame_of_the_same_entered_material_chart
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)[ChartedSpace (ℝ×ℝ) ↥c.val]
 (up:Bool)(J:ℝ×(ℝ×↥c.val)→M)(h:ℝ×↥c.val→ℝ)(z:ℝ×↥c.val)
 (finite:originalOrdinaryFourFrameFiniteConormalAtRealHeight R c up J h z)
 (j:SpaceTimeModel→M)(w:SpaceTimeModel)
 (js:ContMDiffAt NativeSpaceTimeModel STModel ∞ j w)
 (same:(fun s:ℝ=>j (w+s • eAxis 0))=ᶠ[𝓝 0] fun s=>J (z.1,h z+s,z.2)):
 let p:=J (z.1,h z,z.2)
 ∃(d:M→ℝ)(O:Set M),IsOpen O ∧ p∈O ∧
   (∀v:H.outside,v.val∈O→(v∈R.sectionSet↔d v.val=0)) ∧
   MDifferentiableAt STModel RModel d p ∧
   (0:ℝ)<(mfderiv STModel RModel d p (H.timeDirection p):ℝ) ∧
   0<orientedStationaryTime up 1*fderiv ℝ (d∘j) w (eAxis 0):=by
 classical
 intro p
 obtain ⟨l,t,v,A,O,inside,op,here,cut,ds,co,rate⟩:=finite
 let E:=ℝ×(ℝ×ℝ)
 let e:=chartAt (ℝ×ℝ) l
 let K:=fun u:E×ℝ=>J (u.1.1,u.2,e.symm u.1.2)
 let a:E:=(z.1,e z.2)
 let x:E×ℝ:=(a,h z)
 change 0<orientedStationaryTime up 1*fderiv ℝ (A.rho∘K) x ((0:E),1) at rate
 have kd:DifferentiableAt ℝ (A.rho∘K) x:=by
   by_contra no
   rw [fderiv_zero_of_not_differentiableAt no] at rate
   simp at rate
 have orig:j w=p:=by simpa only [zero_smul,add_zero,p] using same.self_of_nhds
 have dd:DifferentiableAt ℝ (A.rho∘j) w:=
   mdifferentiableAt_iff_differentiableAt.mp
    ((show MDifferentiableAt STModel RModel A.rho (j w) from orig.symm ▸ ds).comp w (js.mdifferentiableAt (by simp)))
 let line:=fun s:ℝ=>(a,h z+s)
 have ld:HasDerivAt line ((0:E),1) 0:=(hasDerivAt_const (0:ℝ) a).prodMk ((hasDerivAt_id' (0:ℝ)).const_add (h z))
 have zero:x=line 0:=by simp [line,x]
 have left:=kd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ld zero
 let ray:=fun s:ℝ=>w+s • eAxis 0
 have rd:HasDerivAt ray (eAxis 0) 0:=by
   simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add w
 have rz:w=ray 0:=by simp [ray]
 have right:=dd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) rd rz
 have eq:((A.rho∘j)∘ray)=ᶠ[𝓝 (0:ℝ)] (A.rho∘K)∘line:=by
   filter_upwards [same] with s hs
   change A.rho (j (w+s • eAxis 0))=A.rho (J (z.1,h z+s,e.symm (e z.2)))
   rw [hs,e.left_inv inside]
 have eqlin:= (left.congr_of_eventuallyEq eq).unique right
 exact ⟨A.rho,O,op,here,cut,ds,co,eqlin ▸ rate⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_finite_old_conormal_keeps_its_strict_physical_time_column_in_every_written_frame_of_the_same_entered_material_chart
