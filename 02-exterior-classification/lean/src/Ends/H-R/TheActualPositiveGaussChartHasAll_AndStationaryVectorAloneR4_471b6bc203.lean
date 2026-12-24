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

/-- The actual primitives in this one signed room require no differential rows or
orientations of their own. In particular, the original corrected twist, including
its electromagnetic correction, has the same infinite-order estimates. -/
theorem the_same_true_positive_gaussian_end_pays_all_time_flat_orders_of_its_three_actual_stationary_potentials_without_a_separate_Hodge_or_derivative_read
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
 (X:E→M)(O U:Set E)(o:IsOpen O)(u:IsOpen U)(sub:U⊆O)(uc:IsPreconnected U)(ub:U.Nonempty)
 (xs:ContMDiffOn STModel STModel ∞ X U)(into:MapsTo X U H.outside)
 (side:∀x∈O,axisRead 1 x=0→x∈closure U)(time:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)
 (G F:Cov2)(T:E→E)(ts:ContDiffOn ℝ ∞ T O)(det:∀x∈O,(G x).det<0)
 (met:EqOn G (restMassActualNativeSpacetimeTensorPull X H.g) U)(em:EqOn F (restMassActualNativeSpacetimeTensorPull X H.F) U)
 (gen:∀x∈U,mfderiv STModel STModel X x (T x)=H.T (X x))
 (G₀:∀n i j,gncActualTimeFlatOrder O n (fun z=>G z i j))
 (F₀:∀n i j,gncActualTimeFlatOrder O n (fun z=>F z i j))
 (T₀:∀n i,gncActualTimeFlatOrder O n (fun z=>T z i))
 (P:ℝ)(pos:0<P)(e b w:E→ℝ)(es:ContDiffOn ℝ ∞ e O)(bs:ContDiffOn ℝ ∞ b O)(ws:ContDiffOn ℝ ∞ w O)
 (er:EqOn e (D.electric∘X) U)(br:EqOn b (D.magnetic∘X) U)(wr:EqOn w (D.twist∘X) U)
 (pe:∀z∈O,axisRead 1 z=0→e (z+P • eAxis 0)=e z)
 (pb:∀z∈O,axisRead 1 z=0→b (z+P • eAxis 0)=b z)
 (pw:∀z∈O,axisRead 1 z=0→w (z+P • eAxis 0)=w z):
 ∀n,gncActualTimeFlatOrder O n e ∧ gncActualTimeFlatOrder O n b ∧ gncActualTimeFlatOrder O n w:=by
 obtain ⟨y,hy⟩:=ub
 obtain ⟨σ,unit,sg⟩:=every_true_connected_positive_spacetime_material_writer_has_a_single_original_Hodge_orientation_without_postulating_a_virtual_spacetime_corner
   D.orientation H.g X U u uc y hy into xs (fun x hx=>by rw [←met hx];exact ne_of_lt (det x (sub hx)))
 have ori(x:E)(hx:x∈U):0<σ*D.orientation.sign (X x) ((extChartAt STModel (X x)) (X x))*
   (actualChartJacobian ((extChartAt STModel (X x))∘X) x).det:=by
   rw [the_actual_material_frame_matrix_is_the_jacobian_of_the_same_old_receiving_chart X (X x) x (xs.contMDiffAt (u.mem_nhds hx)) (mem_extChartAt_source (X x))]
   exact sg x hx (X x) (mem_extChartAt_source (X x))
 obtain ⟨_,_,_,d⟩:=the_same_signed_stationary_metric_and_two_form_pay_all_three_true_Ernst_differentials_on_the_positive_material_region_even_if_the_corner_is_not_in_spacetime
    H D X O U o u sub xs into G F T (fun i j=>(G₀ 0 i j).1) (fun i j=>(F₀ 0 i j).1) ts det met em gen σ unit ori
 have readDeriv {f g:E→ℝ}{L:E→L[ℝ]ℝ}{x:E}(hx:x∈U)(eq:EqOn f g U)(dg:HasFDerivAt g L x)(i:Ix4):chartPartial f x i=L (eAxis i):=by
   have h:f =ᶠ[𝓝 x] g:=Filter.mem_of_superset (u.mem_nhds hx) (fun a ha=>eq ha)
   exact congrArg (fun l:E→L[ℝ]ℝ=>l (eAxis i)) (dg.congr_of_eventuallyEq h).fderiv
 have row(B:Cov2)(x:E)(i:Ix4):chartB B x (T x) (eAxis i)=contractTwo (fun y a=>T y a) B x i:=
   actual_native_the_original_written_Killing_covector_reads_the_same_four_lowered_slots B T x i
 apply actual_native_original_periodic_single_sheet_Maxwell_and_corrected_Killing_rows_pay_all_three_same_potential_time_orders_from_only_the_true_inward_side
   G F T σ O U o u side time P pos e b w es bs ws pe pb pw G₀ F₀ T₀ det
 · intro i x hx
   exact (readDeriv hx.1 er (d x hx.1).1 i).trans (row F x i)
 · intro i x hx
   exact (readDeriv hx.1 br (d x hx.1).2.1 i).trans (row _ x i)
 · intro i x hx
   change chartPartial w x i=contractTwo (fun y a=>T y a) (writtenFixedHodge G (writtenKillingTwo G T) σ) x i-
     2*(e x*contractTwo (fun y a=>T y a) (writtenFixedHodge G F σ) x i-b x*contractTwo (fun y a=>T y a) F x i)
   rw [readDeriv hx.1 wr (d x hx.1).2.2 i]
   change chartB _ x (T x) (eAxis i)-2*(D.electric (X x)*chartB _ x (T x) (eAxis i)-D.magnetic (X x)*chartB F x (T x) (eAxis i))=_
   rw [row,row,row]
   change _= _-2*(e x*_-b x*_)
   rw [show e x=D.electric (X x) from er hx.1,show b x=D.magnetic (X x) from br hx.1]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_positive_gaussian_end_pays_all_time_flat_orders_of_its_three_actual_stationary_potentials_without_a_separate_Hodge_or_derivative_read
