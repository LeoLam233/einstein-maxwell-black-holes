import C30RSeatEndsTheActualZeroGravityMaterialReferenceOwnsAWholeAtlasOfSmoothChargedScreenModelsFromTheSameGaussianWriterAndOriginalFields
import C30RSeatEndsTwoAngularReadingsOfTheSameGenuineZeroGravityGaussianHaveOneIntrinsicNearHorizonMetricAndFaradayTensorAfterPositiveDilationOnTheirTrueOverlapR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

private theorem scaled_in_room (x:E){δ w:ℝ}{O V:Set Ω}(wv:w≤δ)(h:V⊆O)
 (inRoom:x∈originalChargedGaussianWrittenRoom w V){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
 actualNHDilation t x∈originalChargedGaussianWrittenRoom δ O:=by
 obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads t x
 have rx:axisRead 1 x∈Ioo (-w) w:=inRoom.1
 have bound:|t*axisRead 1 x|<δ:=by
   rw [abs_mul,abs_of_pos ht.1]
   exact (((mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg (axisRead 1 x))).trans (le_of_eq (one_mul _))).trans_lt (abs_lt.mpr rx)).trans_le wv
 have pos:(actualSingleNullCollarRead (actualNHDilation t x)).2.2=(actualSingleNullCollarRead x).2.2:=Prod.ext aa bb
 refine ⟨?_,mem_univ _,?_⟩
 · change axisRead 1 (actualNHDilation t x)∈Ioo (-δ) δ
   rw [rr];exact abs_lt.mp bound
 · rw [pos];exact h inRoom.2.2

/-- Both original fields glue on every actual chart overlap of the
degenerate end. This applies to the entire atlas produced from one
counted Gaussian; no compatibility or separate signed germ is supplied. -/
theorem the_native_charged_horizon_atlas_of_one_original_counted_Gaussian_pays_both_its_own_metric_and_its_own_Faraday_change_of_variables_on_every_physical_overlap
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(i k:C)(x:E):
 let e:=chartAt Ω i;let e':=chartAt Ω k
 let Φ:=originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k
 x∈originalChargedGaussianWrittenRoom (A i).w (Metric.ball (e i) (A i).d)→
 (Φ x)∈originalChargedGaussianWrittenRoom (A k).w (Metric.ball (e' k) (A k).d)→
 e.symm (x 2,x 3)∈e'.source→
 (A i).A.metric x=actualCoordinatePull Φ (A k).A.metric x ∧
 (A i).A.field x=actualCoordinatePull Φ (A k).A.field x:=by
 intro e e' Φ xi xk source
 let ε:=fun n:ℕ=>(1/2:ℝ)^n*(1/2)
 have ep(n:ℕ):ε n∈Ioo (0:ℝ) 1:=by
   change (1/2:ℝ)^n*(1/2)∈Ioo 0 1
   have pn:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
   exact ⟨by positivity,(mul_le_mul_of_nonneg_right pn (by norm_num : (0:ℝ)≤1/2)).trans_lt (by norm_num)⟩
 have e0:Tendsto ε atTop (𝓝 0):=by
   simpa only [ε,zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)).mul_const (1/2))
 have source_i:(x 2,x 3)∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall xi.2.2))
 have smooth (l:C)(z:E)(hz:z∈originalChargedGaussianWrittenRoom (A l).w (Metric.ball (chartAt Ω l l) (A l).d)) (n:ℕ):
    MDifferentiableAt NativeSpaceTimeModel STModel (originalChargedGaussianAngularWriter j l) (actualNHDilation (ε n) z):=by
   exact ((A l).physical _ (scaled_in_room z (A l).width (fun _ hx=>(A l).ball (Metric.ball_subset_closedBall hx)) hz (ep n))).1.mdifferentiableAt (by simp)
 have di:=(A i).jet ε ep e0 x xi
 have dk:=(A k).jet ε ep e0 (Φ x) xk
 constructor
 · exact the_two_original_angular_charts_of_one_material_Gaussian_receive_the_same_limiting_spacetime_tensor_on_every_genuine_overlap_without_assuming_its_gluing
     j H.g i k x ε (A i).A.metric (A k).A.metric source_i source (smooth i _ xi) (smooth k _ xk) (fun a b=>(di.1 a b).first.value) (fun a b=>(dk.1 a b).first.value)
 · exact the_two_original_angular_charts_of_one_material_Gaussian_receive_the_same_limiting_spacetime_tensor_on_every_genuine_overlap_without_assuming_its_gluing
     j H.F i k x ε (A i).A.field (A k).A.field source_i source (smooth i _ xi) (smooth k _ xk) (fun a b=>(di.2 a b).value) (fun a b=>(dk.2 a b).value)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_charged_horizon_atlas_of_one_original_counted_Gaussian_pays_both_its_own_metric_and_its_own_Faraday_change_of_variables_on_every_physical_overlap
