import TOD2_C30R_ACTUAL_TWO_WAY_COMMUNICATION_ON_THE_ORIGINAL_DOC_EXCLUDES_ANY_LOW_REGION_WITH_TIMELIKE_PHYSICAL_GRADIENT_WITHOUT_CONNECTIVITY_OF_SUBLEVELS_OR_A_SHARED_TIME_ORIENTATION_M221
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.Recovery
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Put a plateau on the actual material radius only after leaving its
inner third.  Relative closedness of one real deep end suffices to glue
the plateau through all other DOC points, and the old far line excludes
the putative timelike radial ground. -/
theorem the_original_DOC_does_not_admit_a_timelike_inward_radius_on_the_whole_deep_side_of_a_named_open_end_disjoint_from_a_true_stationary_far_orbit
    (H:ClassificationInput (M:=M) (S:=S))(U:Set M)(uo:IsOpen U)(doc:U⊆H.outside)
    (r:M→ℝ)(d:ℝ)(dp:0<d)(rs:ContMDiffOn STModel RModel 1 r U)
    (closedTail:IsOpen (H.outside \ (U∩{p|r p≤d})))
    (x:SpaceModel)(hx:H.R<‖x‖)(far:∀t,H.flow.eval t (H.selectedEnd.ι x)∉U)
    (deep:∃p∈U,r p<d/3)
    (dual:∀z∈U,r z<d/3→∃w:TVec z,(∀v,(show ℝ from mfderiv STModel RModel r z v)=H.g z w v) ∧ H.g z w w<0):
    False:=by
  classical
  let b:=d/3
  have bp:0<b:=by dsimp [b];linarith
  let k:=fun a:ℝ=>Real.smoothTransition ((a-b)/b)
  let f:=fun a:ℝ=>(1-k a)*a+k a*d
  have kc:ContDiff ℝ ∞ k:=(Real.smoothTransition.contDiff.comp ((contDiff_id.sub (contDiff_const (c:=b))).div_const b))
  have fc:ContDiff ℝ ∞ f:=((contDiff_const.sub kc).mul contDiff_id).add (kc.mul contDiff_const)
  have low(a:ℝ)(ha:a≤b):f a=a:=by
    have v:(a-b)/b≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) bp.le
    simp [f,k,Real.smoothTransition.zero_of_nonpos v]
  have high(a:ℝ)(ha:2*b≤a):f a=d:=by
    have v:1≤(a-b)/b:=(one_le_div bp).mpr (by linarith)
    simp [f,k,Real.smoothTransition.one_of_one_le v]
  have bound(a:ℝ)(ha:b≤a):b≤f a:=by
    have kd:0≤k a:=Real.smoothTransition.nonneg _
    have ko:k a≤1:=Real.smoothTransition.le_one _
    have da:b≤d:=by dsimp [b];linarith
    change b≤(1-k a)*a+k a*d
    nlinarith only [mul_nonneg (sub_nonneg.mpr ko) (sub_nonneg.mpr ha),mul_nonneg kd (sub_nonneg.mpr da)]
  let P:=fun z:M=>if z∈U then f (r z) else d
  have onU(z:M)(hz:z∈U):P=ᶠ[𝓝 z](f∘r):=by
    filter_upwards [uo.mem_nhds hz] with p hp
    simp [P,hp]
  have sP:ContMDiffOn STModel RModel 1 P H.outside:=by
    intro z hz
    by_cases inside:z∈U
    · have a:=rs.contMDiffAt (uo.mem_nhds inside)
      have smooth:ContMDiffAt STModel RModel 1 (f∘r) z:=(fc.contMDiff.contMDiffAt.of_le (by simp)).comp z a
      exact (smooth.congr_of_eventuallyEq (onU z inside)).contMDiffWithinAt
    · have mem:z∈H.outside \ (U∩{p|r p≤d}):=⟨hz,fun h=>inside h.1⟩
      have same:P=ᶠ[𝓝 z](fun _=>d):=by
        filter_upwards [closedTail.mem_nhds mem] with j hj
        by_cases ju:j∈U
        · have rd:d<r j:=lt_of_not_ge (fun h=>hj.2 ⟨ju,h⟩)
          have jd:2*b≤r j:=by dsimp [b];linarith
          simp [P,ju,high _ jd]
        · simp [P,ju]
      exact ((contMDiffAt_const (c:=d)).congr_of_eventuallyEq same).contMDiffWithinAt
  have stay(t:ℝ):b≤P (H.flow.eval t (H.selectedEnd.ι x)):=by
    simp only [P,if_neg (far t)];dsimp [b];linarith
  have tim(z:M)(hz:z∈H.outside)(small:P z<b):∃w:TVec z,(∀v,(show ℝ from mfderiv STModel RModel P z v)=H.g z w v) ∧ H.g z w w<0:=by
    have inside:z∈U:=by
      by_contra h
      simp only [P,if_neg h] at small
      dsimp [b] at small;linarith
    have eq:P z=f (r z):=if_pos inside
    have lr:r z<b:=lt_of_not_ge (fun h=>not_le_of_gt small (eq ▸ bound _ h))
    have cont:ContinuousAt r z:=(rs.contMDiffAt (uo.mem_nhds inside)).continuousAt
    have germ:P=ᶠ[𝓝 z]r:=by
      filter_upwards [onU z inside,cont.tendsto.eventually (Iio_mem_nhds lr)] with j left hj
      exact left.trans (low _ hj.le)
    obtain ⟨w,id,neg⟩:=dual z inside lr
    exact ⟨w,fun v=>(congrArg (fun L:TVec z→L[ℝ]ℝ=>L v) (germ.mfderiv_eq)).trans (id v),neg⟩
  obtain ⟨q,hq,lr⟩:=deep
  have final:=kn_actual_the_original_two_way_DOC_excludes_any_low_scalar_region_with_timelike_physical_gradient_without_a_connected_shell_or_a_common_time_orientation_on_different_parts_of_the_low_region H x hx P b sP stay tim q (doc hq)
  exact lr.not_ge (by simpa only [P,if_pos hq,low (r q) lr.le] using final)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_DOC_does_not_admit_a_timelike_inward_radius_on_the_whole_deep_side_of_a_named_open_end_disjoint_from_a_true_stationary_far_orbit
