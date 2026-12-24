import C30RSeatEndsTheVerySameSharpClockAndItsNegativeInverseSquareAtEveryOriginalHorizonRimRemainUnchangedOnTheEntirePhysicalStationarySaturation
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]



theorem a_genuine_once_differentiable_scaled_terminal_reading_preserves_the_physical_clock_and_canonical_two_tensor_on_each_actual_stationary_translate
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 {U:Set (OrbitSpace H.flow H.outside)}{depth:OrbitSpace H.flow H.outside→ℝ}(uo:IsOpen U)(T:C30RTod5ActualDeepEndClock adm U depth)
 (X:E→M)(z:E)(reg:MDifferentiableAt STModel STModel X z)
 (sat:X z∈c30rTod5ActualPhysicalSaturation adm U)(time s:ℝ):
 let Y:=H.flow.eval time∘X
 restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z ∧
 T.t (Y z)=time+T.t (X z) ∧ chartPartial (T.t∘Y) z=chartPartial (T.t∘X) z:=by
 intro Y
 have oo:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open adm uo
 have aff(w:E)(h:X w∈c30rTod5ActualPhysicalSaturation adm U):T.t (Y w)=time+T.t (X w):=by
   obtain ⟨p,hp,zp⟩:=h
   change (adm.product.symm p).2∈U at hp
   change T.t (H.flow.eval time (X w))=time+T.t (X w)
   rw [←zp];exact T.affine p hp time
 have out:X z∈H.outside:=by obtain ⟨p,_,eq⟩:=sat;exact eq ▸ p.property
 have matrix:restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z:=by
   funext k j
   change c30rGlobalSharpTensor Qe s (H.flow.eval time (X z)) (mfderiv STModel STModel ((H.flow.eval time)∘X) z (eAxis k)) (mfderiv STModel STModel ((H.flow.eval time)∘X) z (eAxis j))=_
   rw [mfderiv_comp z ((H.metric_stationary time).1.mdifferentiable (by simp) _) reg]
   exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Qe s time (X z) out _ _
 have T0:ContMDiffAt STModel RModel ∞ T.t (X z):=T.tS.contMDiffAt (oo.mem_nhds sat)
 have T1:DifferentiableAt ℝ (T.t∘X) z:=mdifferentiableAt_iff_differentiableAt.mp ((T0.mdifferentiableAt (by simp)).comp z reg)
 have germ:T.t∘Y=ᶠ[𝓝 z] (fun w=>time+(T.t∘X) w):=by
   filter_upwards [reg.continuousAt.preimage_mem_nhds (oo.mem_nhds sat)] with w hw
   exact aff w hw
 have eq:HasFDerivAt (T.t∘Y) (fderiv ℝ (T.t∘X) z) z:=(T1.hasFDerivAt.const_add time).congr_of_eventuallyEq germ
 exact ⟨matrix,aff z sat,funext (fun k=>congrArg (fun f:E→L[ℝ]ℝ=>f (eAxis k)) eq.fderiv)⟩

theorem the_nonzero_determinant_of_the_genuine_written_physical_metric_certifies_differentiability_of_that_same_receiving_map
 {X:E→M}(z:E)(B:MetricField M)
 (d:(restMassActualNativeSpacetimeTensorPull X B z).det≠0)
 :MDifferentiableAt STModel STModel X z:=by
 by_contra nb
 have zero:restMassActualNativeSpacetimeTensorPull X B z=0:=by
   funext i j;change B (X z) (mfderiv STModel STModel X z (eAxis i)) (mfderiv STModel STModel X z (eAxis j))=0
   rw [mfderiv_zero_of_not_mdifferentiableAt nb]
   simp
 exact d (by rw [zero];simp)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_once_differentiable_scaled_terminal_reading_preserves_the_physical_clock_and_canonical_two_tensor_on_each_actual_stationary_translate
#print axioms EMClassification.C30RSeatEnds.the_nonzero_determinant_of_the_genuine_written_physical_metric_certifies_differentiability_of_that_same_receiving_map
