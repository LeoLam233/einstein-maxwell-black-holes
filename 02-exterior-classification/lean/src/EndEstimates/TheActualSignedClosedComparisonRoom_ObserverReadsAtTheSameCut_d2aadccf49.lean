import C30RTod6TheActualPositiveOriginalObserverSamplesAndTheirThreeMeasuredMovingFirstJetsReallyRegisterOnTheClosedEndpointMaterialCoverWithoutAnyOutsidePhysicalParameter
import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm
import C30RTod6BothTrueNullRulersOfThePuncturedSharpMetricGiveTheActualNonlinearRindlerToRegularWriterAnAmbientIsometryOnItsEntirePhysicalPositiveGerm
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem tod6SignedRoomAndPhysicalCoframe (K:Cov2)(p:E)(hs:(K p).transpose=K p)(u v:E):
 chartB K p u v=actualFillingPair4 (K p) u v:=by
 rw [chartB_eval,actualFillingPair4]
 simp only [Finset.sum_mul]
 conv_rhs => rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 have swap:K p j i=K p i j:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) hs
 rw [swap];ring


private theorem theTruePositivePhysicalRoomAlsoOwnsItsCoframe
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν:ℝ)(K:ℝ→Cov2)(O W:Opens E)
 (room:c30rTod6MeasuredClosedPhysicalChart K (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) μ ν O W)
 (s:ℝ)(ss:s∈Icc (0:ℝ) 1)(z:E)(zw:z∈W):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let B:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 0<F z 0→0<F z 1→(B z).transpose=B z ∧ IsUnit (B z).det ∧
  ∃J:E≃L[ℝ]E,∀u v,chartB B z u v=graphMinkowskiPair (J u) (J v):=by
 intro F B ap bp
 let A:=actualCoordinatePull F (K s)
 obtain ⟨neg,_time,_inverse,sym,frame,positive⟩:=(room.2.2 s ss).2 z zw
 have eq:A z=B z:=by
   change A z=c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) z
   rw [c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers]
   exact positive ap bp
 have sy:(B z).transpose=B z:=by rw [←eq];exact sym
 have n:(B z).det<0:=by rw [←eq];exact neg
 have un:IsUnit (B z).det:=isUnit_iff_ne_zero.mpr n.ne
 obtain ⟨J,real⟩:=frame
 refine ⟨sy,un,J,?_⟩
 intro u v
 rw [tod6SignedRoomAndPhysicalCoframe B z sy u v,←eq]
 exact real u v

/-- At every sufficiently late sample the physical metric has its own
Lorentz frame and the graph has positive pressure. The finite observer
can therefore be identified against the *original* shell tangents. There
is no independent coframe, lower pressure, or cone estimate assumed
along the sequence; the single limiting pressure suffices. -/
theorem c30rTod6_at_a_real_fixed_positive_cut_the_actual_closed_chart_and_limit_jet_make_every_late_original_filling_observer_admissible_in_its_own_physical_sharp_metric
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν:ℝ)(K raw:ℝ→Cov2)(O W:Opens E)
 (room:c30rTod6MeasuredClosedPhysicalChart K (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) μ ν O W)
 (s:ℕ→ℝ)(s₀:ℝ)(Z:ℕ→E)(z:E)(D:ℕ→GraphSlopeField)(D₀:GraphSlopeField)
 (sc:Tendsto s atTop (𝓝 s₀))(zc:Tendsto Z atTop (𝓝 z))(ss:s₀∈Icc (0:ℝ) 1)
 (se:∀ᶠ j in atTop,s j∈Icc (0:ℝ) 1)
 (slopes:∀i:Ix3,Tendsto (fun j=>D j (Z j) i) atTop (𝓝 (D₀ z i)))
 (smooth:∀t∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>raw p.1 p.2 i j) (t,v))
 (source:∀t∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→ raw t v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q t) v)
 (factor:∀t∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→0<c30rGlobalL Q t (X v)):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν
 z∈W→0<F z 0→0<F z 1→0<stationaryGraphPressure (G s₀) D₀ z→
 ∀ᶠ j in atTop,let p:=Z j;let B:=G (s j)
  0<c30rGlobalL Q (s j) (X (F p)) ∧ (B p).transpose=B p ∧ IsUnit (B p).det ∧
  (∃L:E≃L[ℝ]E,∀u v,chartB B p u v=graphMinkowskiPair (L u) (L v)) ∧
  0<stationaryGraphPressure B (D j) p:=by
 intro F G inside ap bp press
 have pO:F z∈O:=room.1 inside
 have mat:=c30rTod6_moving_positive_cut_samples_converge_in_all_sixteen_true_sharp_slots_from_the_one_original_signed_material_family
   Q X μ ν raw (O:Set E) s s₀ Z z sc zc O.isOpen ss se smooth source pO ap bp
 have lim:=c30rTod6_a_true_positive_stationary_graph_pressure_already_forces_a_nonsingular_native_metric_at_its_event (G s₀) D₀ z press
 obtain ⟨_,pc⟩:=c30rTod6_the_same_sixteen_true_graph_coefficients_and_three_moving_slopes_pay_the_inverse_and_pressure_limits
   (fun j=>G (s j)) (G s₀) D D₀ Z z lim mat slopes
 have live:∀ᶠ j in atTop,0<stationaryGraphPressure (G (s j)) (D j) (Z j):=pc.eventually (Ioi_mem_nhds press)
 have fc:Tendsto (fun j=>F (Z j)) atTop (𝓝 (F z)):=F.continuous.continuousAt.tendsto.comp zc
 have ca:Tendsto (fun j=>F (Z j) 0) atTop (𝓝 (F z 0)):=(axisRead 0).continuous.continuousAt.tendsto.comp fc
 have cb:Tendsto (fun j=>F (Z j) 1) atTop (𝓝 (F z 1)):=(axisRead 1).continuous.continuousAt.tendsto.comp fc
 filter_upwards [se,zc.eventually (W.isOpen.mem_nhds inside),ca.eventually (Ioi_mem_nhds ap),cb.eventually (Ioi_mem_nhds bp),live] with j sj h ha hb pj
 obtain ⟨sy,un,lor⟩:=theTruePositivePhysicalRoomAlsoOwnsItsCoframe Q X μ ν K O W room (s j) sj (Z j) h ha hb
 exact ⟨factor _ sj _ (room.1 h) ha hb,sy,un,lor,pj⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_at_a_real_fixed_positive_cut_the_actual_closed_chart_and_limit_jet_make_every_late_original_filling_observer_admissible_in_its_own_physical_sharp_metric
