import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_SPACETIME_CURVES_ISSUING_AT_ONE_POINT_WITH_STRICT_FUTURE_TIMELIKE_DIFFERENCE_OF_THEIR_PHYSICAL_VELOCITIES_HAVE_TIMELIKE_ORDERED_ENDPOINTS_FOR_ALL_SUFFICIENTLY_SHORT_POSITIVE_TIMES_R3
import C30RSeatEndsTrueTransverseTimeNormal
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The exterior sign of the actual original null exponential on an ordinary
sheet is fixed by chronology, not by a change in the radial coordinate.
At a real horizon event k-N is strictly future timelike; thus its true
radial endpoint is chronologically before another point on the original
horizon, hence before the marked end. The other chronology is open already.
The time-reversed application gives the same original DOC at a past lip. -/
theorem the_normalized_transverse_null_from_a_genuine_material_generator_really_enters_the_original_exterior_on_its_positive_side
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(hp:p∈H.Hplus)(α β:ℝ→M)(n k:TVec p)
    (a₀:α 0=p)(b₀:β 0=p)(da:MDifferentiableAt RModel STModel α 0)(db:MDifferentiableAt RModel STModel β 0)
    (va:HEq (velocity α 0) n)(vb:HEq (velocity β 0) k)
    (sheet:∀ᶠ r in 𝓝[>] (0:ℝ),β r∈H.HplusClosed)
    (nn:H.g p n n=0)(kk:H.g p k k=0)(kn:H.g p k n=1)
    (nt:0<H.g p n (H.timeDirection p))(kt:H.g p k (H.timeDirection p)<0):
    ∀ᶠ r in 𝓝[>] (0:ℝ),α r∈H.outside:=by
  have nk:H.g p n k=1:=(actualMetric_symmetry H.g H.lorentz p n k).trans kn
  have forward:FutureTimelike H.g H.timeDirection p (k-n):=by
    change H.g p (k-n) (k-n)<0 ∧ H.g p (k-n) (H.timeDirection p)<0
    simp only [map_sub,sub_apply,nn,kk,kn,nk]
    exact ⟨by norm_num,sub_neg_of_lt (kt.trans nt)⟩
  have link:=H.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time p α β n k a₀ b₀ da db va vb forward
  obtain ⟨e,he,pe⟩:=hp.2
  have op (m:M):IsOpen {v|Chronological H.g H.timeDirection m v}:=chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction m
  have tend:Tendsto α (𝓝[>] (0:ℝ)) (𝓝 p):=a₀ ▸ da.continuousAt.continuousWithinAt
  have fut:∀ᶠ r in 𝓝[>] (0:ℝ),Chronological H.g H.timeDirection e (α r):=tend ((op e).mem_nhds pe)
  filter_upwards [sheet,link,fut] with r hr step eff
  have future:Chronological H.g H.timeDirection (α r) (β r):=Relation.TransGen.single step
  have cls:β r∈closure (chronoPast H.g H.timeDirection H.saturatedEnd):=frontier_subset_closure hr
  obtain ⟨z,za,zb⟩:=mem_closure_iff.mp cls _ (op (α r)) future
  have next:Chronological H.g H.timeDirection (α r) z:=za
  obtain ⟨w,win,zw⟩:=zb
  exact ⟨⟨w,win,next.trans zw⟩,⟨e,he,eff⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_normalized_transverse_null_from_a_genuine_material_generator_really_enters_the_original_exterior_on_its_positive_side
