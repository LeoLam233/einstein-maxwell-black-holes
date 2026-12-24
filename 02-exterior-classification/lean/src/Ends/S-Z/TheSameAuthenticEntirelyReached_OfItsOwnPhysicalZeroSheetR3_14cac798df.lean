import C30RSeatEndsTheSignedPhysicalBoostOnAWholeAttainedAngularBodyPreservesTheWeightedOriginalMetricAndFaradayOnActualOpenNativeFourCoordinateRoomsR3
import C30RSeatEndsTheActualNormalBoostPricesEveryLogarithmicRadialStationaryAndAngularWordOfBothPhysicalFieldsAtItsSharpOrderInTheBalancedDiagonalCoframeR3
import C30RSeatEndsTheSameBalancedSignedReturnGermMakesTheOriginalMetricAndFaradayExactlyWeightedAtEveryPointInItsOwnTwoNormalAndGenuineAngularTangentSlots
import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
import TOD4_GRAPH_FACE_ACTUAL_BOOST_TAYLOR_PARITY_R4
import integration_tod3.RestActualNativeSpacetimeTensorPull
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod3.RestHarmonic Tod4 Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]

/-- A compact neighbourhood in the real angular axis, with one genuine
positive radius for the whole neighbourhood, not just its central ray. -/
private theorem oneNativeRoom (O:Opens E)(p:E)(hp:p∈O) :
 ∃ε>0,∃w>0,let K:=Metric.closedBall p ε ∩ {x:E|x 0=0 ∧ x 1=0}
  IsCompact K ∧ ∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈O:=by
 obtain ⟨δ,hδ,inside⟩:=Metric.isOpen_iff.mp O.isOpen p hp
 let v:=eAxis 0+eAxis 1
 let k:=‖v‖+1
 have kp:0<k:=by dsimp [k];positivity
 have small:0<δ/(4*k):=div_pos hδ (mul_pos (by norm_num) kp)
 refine ⟨δ/4,by positivity,δ/(4*k),small,?_⟩
 intro K
 have closed:IsClosed {x:E|x 0=0 ∧ x 1=0}:=
   (isClosed_eq (axisRead 0).continuous (continuous_const (y:=(0:ℝ)))).inter
   (isClosed_eq (axisRead 1).continuous (continuous_const (y:=(0:ℝ))))
 refine ⟨(isCompact_closedBall p (δ/4)).inter_right closed,?_⟩
 intro y hy t ht
 have normt:t*‖v‖≤δ/4:=calc
   t*‖v‖≤t*k:=mul_le_mul_of_nonneg_left (by dsimp [k];linarith) ht.1
   _≤(δ/(4*k))*k:=mul_le_mul_of_nonneg_right ht.2 kp.le
   _=δ/4:=by field_simp
 have hy':‖y-p‖≤δ/4:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy.1
 apply inside
 change dist (y+t • v) p<δ
 rw [dist_eq_norm,show y+t • v-p=(y-p)+t • v by abel]
 refine (norm_add_le _ _).trans_lt ?_
 rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
 linarith

/-- Both tensors here are the original fields at the very same physical
writer. The compact angular patch contains an open angular neighbourhood
of the specified actual mark. The constant can depend on the word, but
the patch and radial width do not. -/
theorem the_same_true_stationary_material_return_on_a_signed_angular_room_gives_the_actual_metric_and_faraday_their_correct_diagonal_orders_for_every_fixed_scaled_physical_differential_word
 (H:ClassificationInput (M:=M) (S:=S))(Y:(Ω)×C→M)(i:C)(T a κ:ℝ)(ga:1<a):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=I.prod I
 let c:=chartAt (ℝ×ℝ) i;let p:=nativeArmNormalCoord i ((0:ℝ×ℝ),i)
 let χ:=fun x:E=>((x 0,x 1),c.symm (x 2,x 3))
 let j:=Y∘χ;let P:=gncActualFourQuadrantBoostCL a
 let g:=restMassActualNativeSpacetimeTensorPull j H.g;let F:=restMassActualNativeSpacetimeTensorPull j H.F
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),ContMDiffAt L STModel ∞ Y z)→
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),H.flow.eval T (Y z)=Y ((a*z.1.1,a⁻¹*z.1.2),z.2))→
 ∃ε>0,∃w>0,let K:=Metric.closedBall p ε ∩ {x:E|x 0=0 ∧ x 1=0}
 ∀f:Cov2,f=g ∨ f=F→∀I:List Ix4,∀b k:Ix4,
  let m:ℝ:=((actualFaceBoostExponent b+actualFaceBoostExponent k:ℤ):ℝ)
  let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>f z b k)
  ∃B≥0,∀y∈K,∀r∈Icc (0:ℝ) w,let z:=y+r • (eAxis 0+eAxis 1)
   (actualGraphFaceMetricSign b*actualGraphFaceMetricSign k=1→|u z-u y|≤B*r^2) ∧
   (actualGraphFaceMetricSign b*actualGraphFaceMetricSign k≠1→|u z|≤B*r):=by
 intro I L c p χ j P g F sm ret
 obtain ⟨O,po,_,smooth,weighted,_⟩:=
   the_signed_stationary_physical_return_keeps_the_original_metric_and_faraday_smooth_and_exactly_boost_weighted_in_each_unchanged_native_angular_room H Y i T a sm ret
 obtain ⟨ε,ep,w,wp,good⟩:=oneNativeRoom O p po
 let K:=Metric.closedBall p ε ∩ {x:E|x 0=0 ∧ x 1=0}
 have compact:IsCompact K:=good.1
 have stay:∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈O:=good.2
 have fixed(y:E)(hy:y∈K):gncActualFourQuadrantBoostCL a y=y:=
  (gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y hy.2.1 hy.2.2)
 have wo(y:E)(hy:y∈K):y∈O:=by simpa only [zero_smul,add_zero] using stay y hy 0 ⟨le_rfl,wp.le⟩
 refine ⟨ε,ep,w,wp,?_⟩
 intro _ f eq word b k
 have fs(j l:Ix4):ContDiffOn ℝ ∞ (fun z=>f z j l) O:=by rcases eq with rfl|rfl;exact (smooth j l).1;exact (smooth j l).2
 have inv(y:E)(hy:y∈K)(j l:Ix4):(fun z=>f z j l)=ᶠ[𝓝 y](fun z=>actualFaceBoostScalar a j*actualFaceBoostScalar a l*f (P z) j l):=by
   filter_upwards [O.isOpen.mem_nhds (wo y hy)] with z hz
   rcases eq with rfl|rfl;exact (weighted z hz j l).1;exact (weighted z hz j l).2
 exact the_actual_two_null_stationary_return_pays_the_quadratic_pure_and_linear_mixed_errors_after_every_log_radial_stationary_or_angular_word_on_the_same_compact_piece κ a ga O K compact w wp f fs fixed stay inv word b k

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_stationary_material_return_on_a_signed_angular_room_gives_the_actual_metric_and_faraday_their_correct_diagonal_orders_for_every_fixed_scaled_physical_differential_word
