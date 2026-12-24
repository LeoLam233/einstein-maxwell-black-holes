import C30RSeatEndsTheThreeSignedErnstCovectorsOfOneGenuineOrVirtuallyCompletedEndHaveTheirFullSmoothValuesAndTheLiteralPhysicalPrimitiveDifferentialsOnEveryActualPositivePoint
import C30RSeatEndsAnyConnectedTruePositiveRegionOfAVirtualOrSignedMaterialEndWriterInheritsOneAndTheSameOriginalOrientationSignWithoutGivingAnEventToItsMissingCornerR2
import C30RSeatEndsTheSameActualPeriodicGaussianMetricAndMaxwellRowsPayAllNormalTimeOrdersOfEveryPhysicalErnstCovectorAndItsThreeOriginalPrimitivesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance OriginalPotentialJets
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Derivatives at a real or virtually recorded sheet may be obtained
from one fixed physical positive chamber: the entire smooth covector
that is determined there extends to its true closure, with the actual
corrected twist and the old ADM constants. -/
theorem the_three_literal_original_Ernst_covectors_on_a_positive_native_room_still_read_the_derivatives_of_the_same_signed_traces_on_its_actual_relative_closure
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
 (X:E→M)(O U:Set E)(o:IsOpen O)(u:IsOpen U)(sub:U⊆O)(uc:IsPreconnected U)(ub:U.Nonempty)
 (xs:ContMDiffOn STModel STModel ∞ X U)(into:MapsTo X U H.outside)
 (G F:Cov2)(T:E→E)(gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
 (fs:∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) O)(ts:ContDiffOn ℝ ∞ T O)(det:∀x∈O,(G x).det<0)
 (met:EqOn G (restMassActualNativeSpacetimeTensorPull X H.g) U)(em:EqOn F (restMassActualNativeSpacetimeTensorPull X H.F) U)
 (gen:∀x∈U,mfderiv STModel STModel X x (T x)=H.T (X x))
 (a b w:E→ℝ)(sa:ContDiffOn ℝ ∞ a O)(sb:ContDiffOn ℝ ∞ b O)(sw:ContDiffOn ℝ ∞ w O)
 (er:EqOn a (D.electric∘X) U)(br:EqOn b (D.magnetic∘X) U)(wr:EqOn w (D.twist∘X) U):
 ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀x∈O,x∈closure U→
 let el:=chartB F x (T x);let ma:=chartB (writtenFixedHodge G F σ) x (T x)
 let ki:=chartB (writtenFixedHodge G (writtenKillingTwo G T) σ) x (T x)
 fderiv ℝ a x=el ∧ fderiv ℝ b x=ma ∧ fderiv ℝ w x=ki-(2:ℝ) • (a x • ma-b x • el):=by
 obtain ⟨y,hy⟩:=ub
 obtain ⟨σ,unit,sg⟩:=every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
   D.orientation H.g X U u uc y hy into xs (fun x hx=>by rw [←met hx];exact ne_of_lt (det x (sub hx)))
 have ori(x:E)(hx:x∈U):0<σ*D.orientation.sign (X x) ((extChartAt STModel (X x)) (X x))*
   (actualChartJacobian ((extChartAt STModel (X x))∘X) x).det:=by
   rw [the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X (X x) x (xs.contMDiffAt (u.mem_nhds hx)) (mem_extChartAt_source (X x))]
   exact sg x hx (X x) (mem_extChartAt_source (X x))
 obtain ⟨ec,mc,kc,d⟩:=the_same_signed_stationary_metric_and_two_form_pay_all_three_true_Ernst_differentials_on_the_positive_material_region_even_if_the_corner_is_not_in_spacetime
    H D X O U o u sub xs into G F T gs fs ts det met em gen σ unit ori
 refine ⟨σ,unit,?_⟩
 intro x hx close el ma ki
 let E₁:=fun z=>chartB F z (T z)
 let E₂:=fun z=>chartB (writtenFixedHodge G F σ) z (T z)
 let E₃:=fun z=>chartB (writtenFixedHodge G (writtenKillingTwo G T) σ) z (T z)
 let L:=fun z=>E₃ z-(2:ℝ) • (a z • E₂ z-b z • E₁ z)
 have transfer (f g:E→(E→L[ℝ]ℝ))(cf:ContinuousAt f x)(cg:ContinuousAt g x)(eq:EqOn f g U):f x=g x:=by
   letI:(𝓝[U] x).NeBot:=mem_closure_iff_clusterPt.mp close
   exact tendsto_nhds_unique_of_eventuallyEq (cf.continuousWithinAt (s:=U)) (cg.continuousWithinAt (s:=U)) (eq.eventuallyEq_of_mem self_mem_nhdsWithin)
 have cd(f:E→ℝ)(sc:ContDiffOn ℝ ∞ f O):ContinuousAt (fderiv ℝ f) x:=
   ((sc.contDiffAt (o.mem_nhds hx)).fderiv_right (m:=∞) (by simp)).continuousAt
 have get {f g:E→ℝ}{c:E→L[ℝ]ℝ}{z:E}(hz:z∈U)(eq:EqOn f g U)(dg:HasFDerivAt g c z):fderiv ℝ f z=c:=
   (dg.congr_of_eventuallyEq (mem_of_superset (u.mem_nhds hz) (fun _ h=>eq h))).fderiv
 have c₁:ContinuousAt E₁ x:=ec.continuousOn.continuousAt (o.mem_nhds hx)
 have c₂:ContinuousAt E₂ x:=mc.continuousOn.continuousAt (o.mem_nhds hx)
 have c₃:ContinuousAt E₃ x:=kc.continuousOn.continuousAt (o.mem_nhds hx)
 have cl:ContinuousAt L x:=c₃.sub ((show ContinuousAt (fun _:E=>(2:ℝ)) x from continuousAt_const).smul (((sa.continuousOn.continuousAt (o.mem_nhds hx)).smul c₂).sub ((sb.continuousOn.continuousAt (o.mem_nhds hx)).smul c₁)))
 refine ⟨transfer _ E₁ (cd a sa) c₁ (fun x hx=>get hx er (d x hx).1),
    transfer _ E₂ (cd b sb) c₂ (fun x hx=>get hx br (d x hx).2.1),?_⟩
 change fderiv ℝ w x=L x
 apply transfer _ L (cd w sw) cl
 intro z hz
 dsimp only [L,E₁,E₂,E₃]
 rw [er hz,br hz]
 exact get hz wr (d z hz).2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_three_literal_original_Ernst_covectors_on_a_positive_native_room_still_read_the_derivatives_of_the_same_signed_traces_on_its_actual_relative_closure
