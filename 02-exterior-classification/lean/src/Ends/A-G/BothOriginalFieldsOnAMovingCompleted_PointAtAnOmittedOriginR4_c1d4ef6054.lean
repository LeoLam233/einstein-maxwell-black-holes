import C30RSeatEndsTheTwoChartsOfTheSameNonmaterialGaussianArmHaveAnActualSmoothAllClockAngularTransitionOnTheClosedQuadrantWithTheCorrectInverseAndTripleLawR3
import TOD2_CORNER_GNC_ACTUAL_CLOSED_OVERLAP_TRUE_FARADAY_CONTINUITY_R5
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

theorem the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room
    (U:Set E)(ou:IsOpen U)(p:E)(pu:p∈U)(a:0≤p 0)(b:0≤p 1):
    p∈closure (U∩{z:E|0<z 0 ∧ 0<z 1}):=by
  let l:=fun t:ℝ=>p+t • eAxis 0+t • eAxis 1
  have lc:Continuous l:=by dsimp [l];fun_prop
  have z:l 0=p:=by simp [l]
  have cv0:Tendsto l (𝓝 (0:ℝ)) (𝓝 p):=by simpa only [z] using (lc.continuousAt : ContinuousAt l (0:ℝ)).tendsto
  have cv:Tendsto l (𝓝[>] (0:ℝ)) (𝓝 p):=cv0.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto cv
  filter_upwards [cv.eventually (ou.eventually_mem pu),(self_mem_nhdsWithin:∀ᶠ t:ℝ in 𝓝[>] 0,0<t)] with t tu tp
  refine ⟨tu,?_,?_⟩
  · change 0<(l t) 0;simpa [l,eAxis] using add_pos_of_nonneg_of_pos a tp
  · change 0<(l t) 1;simpa [l,eAxis] using add_pos_of_nonneg_of_pos b tp

private theorem nativeReadChartB (B:MetricField M)(Y:E→M)(z u v:E):
    chartB (restMassActualNativeSpacetimeTensorPull Y B) z u v=
      B (Y z) (mfderiv NativeSpaceTimeModel STModel Y z u) (mfderiv NativeSpaceTimeModel STModel Y z v):=by
  let J : E →L[ℝ] TVec (Y z) := mfderiv NativeSpaceTimeModel STModel Y z
  symm
  change B (Y z) (J u) (J v)=_
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,chartB_axes]
  rfl

/-- All physical point equalities and differentiations into M occur
strictly on the open positive quadrant. At the possibly missing point
only the two smooth *written* tensor fields and the written change of
coordinates have to exist. Applies to both field tensors, including
under a nontrivial angular stationary motion. -/
theorem the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(U:Set E)(uo:IsOpen U)
    (old new:E→M)(φ:E→E)(G₀ F₀ G₁ F₁:Cov2)
    (reg:∀z∈U,0<z 0→0<z 1→PhysicalRegularAt old (φ z) ∧ PhysicalRegularAt new z)
    (same:∀z∈U,0<z 0→0<z 1→ old (φ z)=H.flow.eval s (new z))
    (gs:∀z∈U,0<z 0→0<z 1→G₀ (φ z)=restMassActualNativeSpacetimeTensorPull old H.g (φ z) ∧
      F₀ (φ z)=restMassActualNativeSpacetimeTensorPull old H.F (φ z) ∧
      G₁ z=restMassActualNativeSpacetimeTensorPull new H.g z ∧ F₁ z=restMassActualNativeSpacetimeTensorPull new H.F z)
    (smooth:∀z∈U,ContDiffAt ℝ ∞ φ z)
    (p:E)(pin:p∈U)(a:0≤p 0)(b:0≤p 1)
    (oldC:∀i j,ContinuousAt (fun z=>G₀ z i j) (φ p) ∧ ContinuousAt (fun z=>F₀ z i j) (φ p))
    (newC:∀i j,ContinuousAt (fun z=>G₁ z i j) p ∧ ContinuousAt (fun z=>F₁ z i j) p):
    ∀u v:E,immersionMetric G₀ φ p u v=chartB G₁ p u v ∧ immersionMetric F₀ φ p u v=chartB F₁ p u v:=by
  let V:=U∩{z:E|0<z 0 ∧ 0<z 1}
  have vo:IsOpen V:=uo.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have limit:p∈closure V:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room U uo p pin a b
  let f:=H.flow.eval s
  have fs:ContMDiff STModel STModel ∞ f:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have pair(z:E)(hz:z∈V)(u v:E):
      immersionMetric G₀ φ z u v=chartB G₁ z u v ∧ immersionMetric F₀ φ z u v=chartB F₁ z u v:=by
    obtain ⟨ro,rn⟩:=reg z hz.1 hz.2.1 hz.2.2
    have ph:MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel φ z:=
      mdifferentiableAt_iff_differentiableAt.mpr ((smooth z hz.1).differentiableAt (by decide))
    have eq:(old∘φ)=ᶠ[𝓝 z](f∘new):=(vo.eventually_mem hz).mono (fun x h=>same x h.1 h.2.1 h.2.2)
    have d:=eq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel)
    rw [mfderiv_comp z (ro.1.mdifferentiableAt (by decide)) ph,
      mfderiv_comp z (fs.mdifferentiable (by decide) _) (rn.1.mdifferentiableAt (by decide)),mfderiv_eq_fderiv] at d
    have column(u:E):mfderiv NativeSpaceTimeModel STModel old (φ z) (fderiv ℝ φ z u)=
        mfderiv STModel STModel f (new z) (mfderiv NativeSpaceTimeModel STModel new z u):=DFunLike.congr_fun d u
    obtain ⟨og,of',ng,nf⟩:=gs z hz.1 hz.2.1 hz.2.2
    have mat(B:MetricField M)(hB:StationaryTensor H.flow B)(g h:Cov2)
        (g₀:g (φ z)=restMassActualNativeSpacetimeTensorPull old B (φ z))
        (g₁:h z=restMassActualNativeSpacetimeTensorPull new B z):immersionMetric g φ z u v=chartB h z u v:=by
      change chartB g (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v)=chartB h z u v
      have lr:chartB g (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v)=chartB (restMassActualNativeSpacetimeTensorPull old B) (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v):=by
        simp only [chartB_eval,g₀]
      have rr:chartB h z u v=chartB (restMassActualNativeSpacetimeTensorPull new B) z u v:=by simp only [chartB_eval,g₁]
      rw [lr,rr,nativeReadChartB,nativeReadChartB,column,column,same z hz.1 hz.2.1 hz.2.2]
      exact ((hB s).2 (new z) _ _).symm
    exact ⟨mat H.g H.metric_stationary G₀ G₁ og ng,mat H.F H.field_stationary F₀ F₁ of' nf⟩
  intro u v
  have r:ContDiffAt ℝ 2 φ p:=(smooth p pin).of_le (by simp)
  exact ⟨gnc_actual_closed_overlap_preserves_same_physical_two_field_without_connection limit r (fun i j=>(oldC i j).1) (fun i j=>(newC i j).1)
    (fun z h x y=>(pair z h x y).1) u v,
    gnc_actual_closed_overlap_preserves_same_physical_two_field_without_connection limit r (fun i j=>(oldC i j).2) (fun i j=>(newC i j).2)
    (fun z h x y=>(pair z h x y).2) u v⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M
