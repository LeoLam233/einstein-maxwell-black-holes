import TOD6_OTHER_END_ACTUAL_THE_NATIVE_INVERSE_OF_THE_GENUINE_SMOOTH_NULL_GENERATOR_FLOW_AND_ALL_ITS_ANGULAR_SCREEN_LABELS_ARE_SMOOTH_OF_ALL_ORDERS
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem an_existing_differentiable_inverse_of_a_genuine_smooth_coordinate_map_is_itself_smooth_at_the_same_actual_point_by_uniqueness_of_the_local_inverse
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a:E→F) (b:F→E) (x:F) (ah:ContDiffAt ℝ ∞ a (b x)) (bh:DifferentiableAt ℝ b x)
    (left:b ∘ a=ᶠ[𝓝 (b x)] id) (right:a ∘ b=ᶠ[𝓝 x] id):
    ContDiffAt ℝ ∞ b x:=by
  let L:=fderiv ℝ a (b x)
  let K:=fderiv ℝ b x
  have center:a (b x)=x:=right.self_of_nhds
  have da:HasFDerivAt a L (b x):=(ah.differentiableAt (by simp)).hasFDerivAt
  have db:HasFDerivAt b K x:=bh.hasFDerivAt
  have db':HasFDerivAt b K (a (b x)):=center.symm ▸ db
  have KJ:K.comp L=ContinuousLinearMap.id ℝ E:=((db'.comp (b x) da).congr_of_eventuallyEq left.symm).unique (hasFDerivAt_id (b x))
  have JK:L.comp K=ContinuousLinearMap.id ℝ F:=((da.comp x db).congr_of_eventuallyEq right.symm).unique (hasFDerivAt_id x)
  let J:E≃L[ℝ]F:=
    { toFun:=L
      invFun:=K
      left_inv:=fun z=>DFunLike.congr_fun KJ z
      right_inv:=fun z=>DFunLike.congr_fun JK z
      map_add':=L.map_add
      map_smul':=L.map_smul
      continuous_toFun:=L.continuous
      continuous_invFun:=K.continuous }
  have dj:HasFDerivAt a J.toContinuousLinearMap (b x):=da
  let H:=ah.toOpenPartialHomeomorph a dj (by simp)
  have src:b x∈H.source:=ah.mem_toOpenPartialHomeomorph_source dj (by simp)
  have germ:∀ᶠ y in 𝓝 x,b y∈H.source:=bh.continuousAt.eventually (H.open_source.mem_nhds src)
  have eq:b=ᶠ[𝓝 x] H.symm:=by
    filter_upwards [right,germ] with y h u
    have k:H.symm (a (b y))=b y:=H.left_inv u
    have ay:a (b y)=y:=h
    rw [ay] at k
    exact k.symm
  have smooth:ContDiffAt ℝ ∞ H.symm x:=center ▸ ah.to_localInverse dj (by simp)
  exact smooth.congr_of_eventuallyEq eq
end
end EMClassification
#print axioms EMClassification.an_existing_differentiable_inverse_of_a_genuine_smooth_coordinate_map_is_itself_smooth_at_the_same_actual_point_by_uniqueness_of_the_local_inverse
