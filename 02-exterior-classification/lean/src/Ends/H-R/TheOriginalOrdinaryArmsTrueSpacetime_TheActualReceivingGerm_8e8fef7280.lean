import C30RSeatEndsTheActualPositiveOrdinaryClosedSwitchHasItsTrueGaussianSpacetimeReadingOnAnOpenFourGermAtBothEndpointsInTheTwoUnequalRatiosAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
import C30RSeatEndsEveryNonsingularPhysicalTerminalPullbackReadsTheTrueClockAndTheSameCanonicalErnstMetricOnAllRealStationaryTranslatesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function ClassificationInput Matrix Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

/-- A literal reading on the installed cut, rather than a new extension of
the original field to a missing corner.  Only the original signed-coordinate
events and the true differentiable coordinate change are used. -/
theorem the_raw_side_of_the_physically_installed_ordinary_gaussian_switch_under_the_actual_four_dimensional_receiving_zoom_is_the_same_canonical_Ernst_tensor_on_every_stationary_translate
 {K:Set Q}{d:K→ℝ}{TIndex C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualFillingOriginalInteriorAndTerminalCharts d Q TIndex Ω)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (j:TIndex)(p:Q)(page:Bool)(s T ε μ ν κ T₀:ℝ)(J₀:ℝ→ℝ×C→M)(k:C)
 (B:ActualNativeGaussianFermiWriter H J₀ κ T₀ k)(center:Ω)(h:E→E)(z:E):
 let cover:=A.closedWrittenDoubleCover.repackNative L
 let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N cover (.inr j)
 let raw:=fun w:E=>c30rTod5RawFromOneActualOriginalHome N Qe cover (.inr j) page p s (actualAxisRepack w).2
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let y:=c30rTod5LiftArmScreen center
 let f:=fun w=>y+ε • ψ w
 (actualAxisRepack (h z)).2∈cover.trueTransitionDomain (.inr j) (.inl (page,p))→
 ContDiffAt ℝ ∞ h z→ f z∈B.O→0<f z 0→0<f z 1→
 ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘f))=ᶠ[𝓝 z] (V∘h)→
 (fun w=>(ε⁻¹^2) • actualCoordinatePull h raw w)=ᶠ[𝓝 z]actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε y ψ:=by
 intro cover V raw ψ y f pos dh inside za zb ev
 obtain ⟨ps,_⟩:=both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ
 have df:ContDiff ℝ ∞ f:=(contDiff_const (c:=y)).add ((contDiff_const (c:=ε)).smul (show ContDiff ℝ ∞ ψ from ps))
 have h1:ContDiffAt ℝ 1 h z:=dh.of_le (by simp)
 have hnear:∀ᶠ v in 𝓝 z,DifferentiableAt ℝ h v:=(h1.eventually (by norm_num)).mono (fun _ hw=>hw.differentiableAt (by norm_num))
 have regular:=the_actual_raw_side_of_the_installed_switch_is_the_literal_four_tensor_on_the_same_terminal_writer_after_its_genuine_spacetime_change_on_the_entire_positive_germ N Qe A L native (.inr j) p page s h _ z pos (dh.differentiableAt (by simp)) hnear ev
 have live:∀ᶠ w in 𝓝 z,f w∈B.O:=df.continuous.continuousAt.preimage_mem_nhds (B.O.isOpen.mem_nhds inside)
 have aa:∀ᶠ w in 𝓝 z,0<f w 0:=((axisRead 0).continuous.comp df.continuous).continuousAt.preimage_mem_nhds (Ioi_mem_nhds za)
 have bb:∀ᶠ w in 𝓝 z,0<f w 1:=((axisRead 1).continuous.comp df.continuous).continuousAt.preimage_mem_nhds (Ioi_mem_nhds zb)
 filter_upwards [regular,live,aa,bb] with w eq live ap bp
 obtain ⟨_,outside,metric,_⟩:=B.raw (f w) live ap bp
 have bd:MDifferentiableAt STModel STModel (actualArmSpacetimeRead J₀ κ k) (f w):=the_nonzero_determinant_of_the_genuine_written_physical_metric_certifies_differentiability_of_that_same_receiving_map (f w) H.g (by rw [←metric];exact (B.negative (f w) live).ne)
 have fd:DifferentiableAt ℝ f w:=df.differentiable (by simp) w
 have md:MDifferentiableAt STModel STModel ((actualArmSpacetimeRead J₀ κ k)∘f) w:=bd.comp w fd.mdifferentiableAt
 have flowEq:restMassActualNativeSpacetimeTensorPull ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘f)) (c30rGlobalSharpTensor Qe s) w=
      restMassActualNativeSpacetimeTensorPull ((actualArmSpacetimeRead J₀ κ k)∘f) (c30rGlobalSharpTensor Qe s) w:=by
    funext i j
    change c30rGlobalSharpTensor Qe s (H.flow.eval T ((actualArmSpacetimeRead J₀ κ k) (f w))) (mfderiv STModel STModel ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘f)) w (eAxis i)) (mfderiv STModel STModel ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘f)) w (eAxis j))=_
    rw [mfderiv_comp w ((H.metric_stationary T).1.mdifferentiable (by simp) _) md]
    exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Qe s T ((actualArmSpacetimeRead J₀ κ k) (f w)) outside _ _
 have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut (actualArmSpacetimeRead J₀ κ k) ((actualArmSpacetimeRead J₀ κ k)∘f) (c30rGlobalSharpTensor Qe s) f w fd bd (Filter.Eventually.of_forall fun _=>rfl)
 have jac:actualChartJacobian f w=normalizedRindlerShapeJacobian f w:=by
    funext i j
    change fderiv ℝ (fun x=>f x i) w (eAxis j)=(fderiv ℝ f w (eAxis j)) i
    have e:HasFDerivAt ((axisRead i)∘f) ((axisRead i).comp (fderiv ℝ f w)) w:=(axisRead i).hasFDerivAt.comp w fd.hasFDerivAt
    rw [show (fun x=>f x i)=(axisRead i)∘f from rfl,e.fderiv];rfl
 change (ε⁻¹^2) • actualCoordinatePull h raw w=_
 rw [eq,flowEq,pull]
 change (ε⁻¹^2) • ((actualChartJacobian f w).transpose*_*(actualChartJacobian f w))=_
 rw [jac];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_raw_side_of_the_physically_installed_ordinary_gaussian_switch_under_the_actual_four_dimensional_receiving_zoom_is_the_same_canonical_Ernst_tensor_on_every_stationary_translate
