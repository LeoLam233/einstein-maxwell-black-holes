import C30RSeatEndsTheOriginalOrdinaryArmsTrueSpacetimeReadingOnThePhysicalSignedDoubleKeepsTheCanonicalErnstTensorInItsUnequalNormalCoordinatesThroughoutTheActualReceivingGerm
namespace EMClassification.C30RSeatEnds
open Set Filter Function ClassificationInput Matrix Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

/-- Both unequal regular Gaussian normal ratios and the two mixed Fermi
axes are covered with the same true spacetime writer.  The constant time
translation can be arbitrarily large; it is not applied to its estimates. -/
theorem the_actual_positive_ratio_material_writer_has_its_original_all_time_scaled_Ernst_tensor_on_the_whole_untouched_positive_spacetime_germ
 (Qe:ActualNormalizedErnstPotentials H)(X₀:E→M)(μ ν κ ε T:ℝ)(c z:E):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun w:E=>c+ε • ψ w
 let X:=(H.flow.eval T)∘(X₀∘f)
 (∀ᶠ w in 𝓝 z,PhysicalRegularAt X₀ (f w) ∧ X₀ (f w)∈H.outside)→
 ContMDiffAt STModel STModel ∞ X z ∧
 ∀s:ℝ,(fun w=>(ε⁻¹^2) • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) w)
       =ᶠ[𝓝 z]actualRindlerShrunkFourTensor X₀ Qe s ε c ψ:=by
 intro ψ f X regular
 obtain ⟨ps,_⟩:=both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ
 have df:ContDiff ℝ ∞ f:=(contDiff_const (c:=c)).add ((contDiff_const (c:=ε)).smul (show ContDiff ℝ ∞ ψ from ps))
 have gs:ContMDiff STModel STModel ∞ (H.flow.eval T):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have atz:=regular.self_of_nhds
 refine ⟨(gs _).comp z (atz.1.1.comp z df.contDiffAt.contMDiffAt),?_⟩
 intro s
 filter_upwards [regular] with w live
 have bd:MDifferentiableAt STModel STModel X₀ (f w):=live.1.1.mdifferentiableAt (by simp)
 have fd:DifferentiableAt ℝ f w:=df.differentiable (by simp) w
 have md:MDifferentiableAt STModel STModel (X₀∘f) w:=bd.comp w fd.mdifferentiableAt
 have flowEq:restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) w=
      restMassActualNativeSpacetimeTensorPull (X₀∘f) (c30rGlobalSharpTensor Qe s) w:=by
   funext i j
   change c30rGlobalSharpTensor Qe s (H.flow.eval T (X₀ (f w))) (mfderiv STModel STModel ((H.flow.eval T)∘(X₀∘f)) w (eAxis i)) (mfderiv STModel STModel ((H.flow.eval T)∘(X₀∘f)) w (eAxis j))=_
   rw [mfderiv_comp w (gs.mdifferentiable (by simp) _) md]
   exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Qe s T (X₀ (f w)) live.2 _ _
 have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut X₀ (X₀∘f) (c30rGlobalSharpTensor Qe s) f w fd bd (Filter.Eventually.of_forall fun _=>rfl)
 have jac:actualChartJacobian f w=normalizedRindlerShapeJacobian f w:=by
   funext i j
   change fderiv ℝ (fun x=>f x i) w (eAxis j)=(fderiv ℝ f w (eAxis j)) i
   have e:HasFDerivAt ((axisRead i)∘f) ((axisRead i).comp (fderiv ℝ f w)) w:=(axisRead i).hasFDerivAt.comp w fd.hasFDerivAt
   rw [show (fun x=>f x i)=(axisRead i)∘f from rfl,e.fderiv];rfl
 rw [flowEq,pull]
 change (ε⁻¹^2) • ((actualChartJacobian f w).transpose*_*(actualChartJacobian f w))=_
 rw [jac];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_ratio_material_writer_has_its_original_all_time_scaled_Ernst_tensor_on_the_whole_untouched_positive_spacetime_germ
