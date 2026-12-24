import TOD6_OTHER_END_ACTUAL_C30R_THE_WRITTEN_IMMERSION_OF_EACH_ACTUAL_PHYSICAL_CORNER_FOOT_CHART_HAS_RANK_THREE_ON_A_FULL_OPEN_ROOM_AND_NULL_CLOCK_PAIRINGS_ON_ITS_REAL_CLOSED_HALF_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SIGNED_CORNER_CLOCK_ACCELERATION_HAS_A_SMOOTH_WRITTEN_QUOTIENT_ON_A_FULL_NEIGHBORHOOD_FROM_ONE_TRUE_TRANSVERSE_VECTOR_AND_A_HALF_ROOM_RADICAL_IS_ENOUGH_FOR_ITS_GEODESIC_EQUATION_R3
import TOD6_OTHER_END_ACTUAL_A_CLOSED_PHYSICAL_CONSTRAINT_ON_THE_POSITIVE_CLOCK_HALF_OF_A_TRUE_PRODUCT_CHART_HOLDS_ON_ITS_WHOLE_CLOSED_HALF_NEAR_THE_SAME_CORNER_WITH_NO_SIGNED_CONTINUATION_ASSUMPTION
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

namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem the_true_native_foot_of_each_physical_bifurcate_face_owns_a_single_smooth_nonaffinity_for_its_own_clock_and_its_true_pregeodesic_equation_extends_to_the_whole_closed_half_including_the_original_corner
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U:Set M}(A:D.ActualPhysicalFootChart b U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=V×ℝ;let e:=extChartAt STModel p;let j:=e∘A.flow
    let K:=fun v:E=>fderiv ℝ j v ((0:V),1);let acc:=fun v:E=>immersionA (coordTensor H.g p) j v ((0:V),1)
    ∃κ:E→ℝ,∀ᶠ v:E in 𝓝 0,ContDiffAt ℝ ∞ κ v ∧ ContDiffAt ℝ ∞ j v ∧ (0≤v.2→acc v=κ v • K v):=by
  intro V E e j K acc
  let G:=coordTensor H.g p
  let B:=fun v:E=>chartB G (j v)
  let W:E:=(0,1)
  have rank:Module.finrank ℝ (E×ℝ)=Module.finrank ℝ SpaceTimeModel:=by
    change Module.finrank ℝ ((OriginalCornerTransversePlane D.axis×ℝ)×ℝ)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    rw [Module.finrank_prod,Module.finrank_prod,original_corner_true_transverse_plane_finrank D.axis D.unit_axis,Module.finrank_self,finrank_euclideanSpace_fin]
  have room:=A.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
  have center:=room.self_of_nhds
  have wn:W≠0:=by
    intro h
    have q:=congrArg (fun z:E=>z.2) h
    exact one_ne_zero q
  have kn:K 0≠0:=fun h=>wn (center.2.2.1 (h.trans (map_zero (fderiv ℝ j 0)).symm))
  have target:j 0∈e.target:=e.map_source center.1
  have non:∃n:SpaceTimeModel,B 0 n (K 0)≠0:=by
    by_contra! ort
    let J:=mfderiv STModel STModel e.symm (j 0)
    have bij:Bijective J:=actualWrittenInverseDerivative_bijective p (j 0) target
    have kk:J (K 0)=0:=by
      apply actualLorentz_nondegenerate H.g H.lorentz (e.symm (j 0)) (J (K 0))
      intro z
      obtain ⟨u,rfl⟩:=bij.2 z
      exact (chartB_physical H.g p (j 0) u (K 0)).symm.trans (ort u)
    exact kn (bij.1 (kk.trans J.map_zero.symm))
  obtain ⟨n,nz⟩:=non
  let κ:=fun v:E=>B v n (acc v)/B v n (K v)
  have g0:ContDiffAt ℝ ∞ (chartB G) (j 0):=(actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds target)
  have b0:ContDiffAt ℝ ∞ B 0:=by
    change ContDiffAt ℝ ∞ (chartB G ∘ j) 0
    exact g0.comp 0 center.2.1
  have k0:ContDiffAt ℝ ∞ K 0:=(center.2.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have den:∀ᶠ v in 𝓝 (0:E),B v n (K v)≠0:=((b0.clm_apply contDiffAt_const).clm_apply k0).continuousAt.eventually_ne nz
  have raw:∀ᶠ v in 𝓝 (0:E),ContDiffAt ℝ ∞ κ v ∧ ContDiffAt ℝ ∞ acc v ∧ ContDiffAt ℝ ∞ K v ∧ (0<v.2→acc v=κ v • K v):=by
    filter_upwards [room,den,eventually_eventually_nhds.mpr room] with v data price nearby
    have gain:=H.a_physical_null_immersion_of_codimension_one_needs_only_one_nonorthogonal_vector_to_read_both_its_smooth_nonaffinity_and_the_true_pregeodesic_equation_on_the_side_where_it_is_null p j v W n rank data.2.1 (e.map_source data.1) data.2.2.1 price
    refine ⟨gain.1,gain.2.1,gain.2.2.1,?_⟩
    intro pos
    apply gain.2.2.2
    have openHalf:∀ᶠ u:E in 𝓝 v,0<u.2:=(continuous_snd.tendsto v).eventually (Ioi_mem_nhds pos)
    filter_upwards [nearby,openHalf] with u ru pu
    exact ru.2.2.2 pu.le
  let defect:=fun v:E=>acc v-κ v • K v
  have cr:∀ᶠ v in 𝓝 (0:E),ContinuousAt defect v ∧ (0<v.2→defect v∈({0}:Set SpaceTimeModel)):=by
    filter_upwards [raw] with v d
    exact ⟨d.2.1.continuousAt.sub (d.1.continuousAt.smul d.2.2.1.continuousAt),fun h=>sub_eq_zero.mpr (d.2.2.2 h)⟩
  have closed:=continuous_closed_constraints_on_an_actual_open_positive_clock_half_hold_up_to_its_true_corner_on_a_single_original_product_neighborhood (0:V) defect {0} isClosed_singleton cr
  refine ⟨κ,?_⟩
  filter_upwards [raw,room,closed] with v all0 sh cl
  exact ⟨all0.1,sh.2.1,fun h=>sub_eq_zero.mp (cl h)⟩
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_true_native_foot_of_each_physical_bifurcate_face_owns_a_single_smooth_nonaffinity_for_its_own_clock_and_its_true_pregeodesic_equation_extends_to_the_whole_closed_half_including_the_original_corner
