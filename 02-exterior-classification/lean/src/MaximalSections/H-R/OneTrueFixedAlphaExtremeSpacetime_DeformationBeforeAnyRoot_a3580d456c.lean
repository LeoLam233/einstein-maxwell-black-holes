import C30RTod5TheTrueExtremeFixedAlphaScreenForcesTheOriginalKillingNormAwayFromOneUniformlyThroughZeroParameter
import C30RTod5TheSameTrueFixedAlphaKillingColumnAndOldEndpointMetricBoundTheOriginalKillingNormBeforeAnyGraphR2
import C30RTod5TheLiteralOriginalErnstComparisonCubeRootHasOneUniformUpperBoundOnItsActualFourPhysicalScalarRangesBeforeAnyPositiveParameterRootR2

namespace EMClassification.Tod4
open Set Function Topology Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- The actual extreme background is measured before selecting any compact
root. Its bounded original potentials and the strictly spacelike screen of
the old canonical metric supply one true base-lapse normalization on the
entire closed parameter interval. -/
theorem c30rTod5_one_actual_extreme_fixed_alpha_writer_pays_one_original_positive_band_independent_cube_root_bound_for_every_future_comparison_graph
    (Qe:ActualNormalizedErnstPotentials H)(X:ℝ→E→M)(T:ℝ→E→E)(W:Set E)
    (η A D C:ℝ)(ηp:0<η)(A0:0≤A)(D0:0≤D):
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe 1)
    (∀ε∈Ioo (0:ℝ) η,∀z∈W,
      IsUnit (G ε z).det ∧ (G ε z).transpose=G ε z ∧
      (∃L:E≃L[ℝ]E,∀u v,chartB (G ε) z u v=graphMinkowskiPair (L u) (L v)) ∧
      0<graphActualClockSquare (G ε) (axisRead 0) z ∧
      (∀i j:Ix4,|G ε z i j|≤A) ∧
      mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z) ∧
      |T ε z 0|≤ε ∧ ‖T ε z‖≤D ∧
      |Qe.a (X ε z)|≤C ∧ |Qe.b (X ε z)|≤C ∧ |Qe.ψ (X ε z)|≤C)→
    ∃η₀>0,∃L≥1,∀ε∈Ioo (0:ℝ) η₀,∀z∈W,
      c30rOriginalF H (X ε z)≤1/2 ∧
      ∀s∈Icc (0:ℝ) 1,(c30rGlobalL Qe s (X ε z))^(1/3:ℝ)≤L:=by
  intro G ambient
  let B:=16*A*D^2
  let K:=8*A*D
  have k0:0≤K:=by dsimp only [K];positivity
  let η₀:=min η (1/(2*(1+K)))
  have η₀p:0<η₀:=lt_min ηp (div_pos one_pos (by positivity))
  obtain ⟨L,L₁,price⟩:=
    c30rTod5_the_actual_extreme_f_separation_gives_one_true_cube_root_lapse_price_through_the_closed_parameter_endpoint_zero Qe B C
  refine ⟨η₀,η₀p,L,L₁,?_⟩
  intro ε he z hz
  have late:ε∈Ioo (0:ℝ) η:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  obtain ⟨det,sym,lor,clock,coeff,push,small,Tsize,ap,bp,tp⟩:=ambient ε late z hz
  have den:0<2*(1+K):=by positivity
  have scale:ε*(2*(1+K))<1:=(lt_div_iff₀ den).mp (he.2.trans_le (min_le_right _ _))
  have fx:c30rOriginalF H (X ε z)≤ε*K:=
    c30rTod5_the_extreme_physical_time_screen_and_its_same_small_Killing_time_leg_bound_original_f_without_a_positive_parameter_head
      Qe (X ε) z (T ε z) A D ε A0 D0 he.1.le small Tsize push det sym lor clock coeff
  have upper:c30rOriginalF H (X ε z)≤1/2:=
    fx.trans (by nlinarith only [scale,he.1])
  have fxabs:|c30rOriginalF H (X ε z)|≤B:=
    c30rTod5_the_old_endpoint_of_one_genuine_fixed_alpha_metric_room_bounds_its_own_original_Killing_norm_by_its_measured_four_columns
      Qe (X ε) z (T ε z) A D A0 D0 push coeff Tsize
  exact ⟨upper,fun s ss=>price s ss (X ε z) (abs_le.mp fxabs).1 upper ap bp tp⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_extreme_fixed_alpha_writer_pays_one_original_positive_band_independent_cube_root_bound_for_every_future_comparison_graph
