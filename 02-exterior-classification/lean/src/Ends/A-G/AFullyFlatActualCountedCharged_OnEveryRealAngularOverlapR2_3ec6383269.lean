import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
import C30RSeatEndsAtEachFlatOriginalChargedHorizonRoomItsActualScreenMetricHasASmoothEuclideanWriterOnTheSameWholeConvexAngularBallR2
import C30RSeatEndsAnActualSmoothEuclideanWriterOfTheNativePositiveScreenHasATwoSidedRegularCenteredOpenAngularRoomRetainingTheOriginalGramOnItsWholeSourceR2
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- Ricci-flatness of the physical screen itself supplies centered genuine Euclidean
rooms covering the original carrier. Their Gram law lives on the entire common
source with the very same native angle chart of the original spacetime writer. -/
theorem if_all_the_actual_charged_horizon_screens_are_flat_the_original_counted_label_is_covered_by_centered_smooth_Euclidean_charts_reading_the_same_original_metric_on_all_their_sources
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
 (flat:∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→
   let h:=(A i).A;actualNHNativeScreenRicci h.a h.b h.c (chargedGaussianAngleInjection y) 0 0=0):
 ∃a:C→OpenPartialHomeomorph C Y,∀i:C,let c:=chartAt Y i;let T:=a i
 i∈T.source ∧ (∀x∈T.source,x∈c.source ∧ c x∈Metric.ball (c i) (A i).d) ∧
 ContMDiffOn PC PC ∞ T T.source ∧ ContMDiffOn PC PC ∞ T.symm T.target ∧
 ∀x∈T.source,∀u v:Y,let z:=c x;let J:=fderiv ℝ (T ∘ c.symm) z
 (J u).1*(J v).1+(J u).2*(J v).2=chargedTrueScreenG (A i).A (chargedGaussianAngleInjection z) u v:=by
 classical
 let Spec (i:C)(T:OpenPartialHomeomorph C Y):Prop:=
   let c:=chartAt Y i
   i∈T.source ∧ (∀x∈T.source,x∈c.source ∧ c x∈Metric.ball (c i) (A i).d) ∧
   ContMDiffOn PC PC ∞ T T.source ∧ ContMDiffOn PC PC ∞ T.symm T.target ∧
   ∀x∈T.source,∀u v:Y,let z:=c x;let J:=fderiv ℝ (T ∘ c.symm) z
   (J u).1*(J v).1+(J u).2*(J v).2=chargedTrueScreenG (A i).A (chargedGaussianAngleInjection z) u v
 change ∃a:C→OpenPartialHomeomorph C Y,∀i,Spec i (a i)
 have loc(i:C):∃T,Spec i T:=by
   let c:=chartAt Y i;let R:=A i
   let B:=Metric.ball (c i) R.d
   let L:=chargedGaussianAngleInjection
   let U:=originalChargedGaussianWrittenRoom R.δ R.O
   have op:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod R.op)).preimage actualSingleNullCollarRead.continuous
   have pos:∀z∈U,0<R.A.a z:=fun z hz=>((owns i).2.2.2.2.2 z hz).1
   have dp:0<R.δ:=lt_of_lt_of_le R.positive.1 R.width
   have axis:MapsTo L B U:=by
     intro t ht
     have coords:actualSingleNullCollarRead (L t)=(0,0,t):=by ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
     change actualSingleNullCollarRead (L t)∈Ioo (-R.δ) R.δ×ˢ((univ:Set ℝ)×ˢR.O)
     rw [coords];exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall ht)⟩
   obtain ⟨X,xs,read⟩:=a_flat_actual_Einstein_Maxwell_screen_in_the_original_signed_Gaussian_room_has_a_smooth_Euclidean_writer_paying_its_own_physical_metric_on_every_pair_of_angular_vectors R.A op pos B Metric.isOpen_ball (convex_ball _ _) axis (flat i)
   have center:c i∈B:=Metric.mem_ball_self R.positive.2
   have tgt:B⊆c.target:=fun y hy=>R.sub (R.ball (Metric.ball_subset_closedBall hy))
   exact a_genuine_Euclidean_writer_of_its_own_positive_angular_screen_is_a_centered_smooth_open_chart_with_a_true_smooth_inverse_and_identical_original_metric_readings R.A i B Metric.isOpen_ball center tgt axis (fun y hy=>pos (L y) (axis hy)) X xs read
 exact ⟨fun i=>Classical.choose (loc i),fun i=>Classical.choose_spec (loc i)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.if_all_the_actual_charged_horizon_screens_are_flat_the_original_counted_label_is_covered_by_centered_smooth_Euclidean_charts_reading_the_same_original_metric_on_all_their_sources
