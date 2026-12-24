import TOD6_OTHER_END_ACTUAL_TRUE_CLOCK_SHIFT_DROPS_OUT_OF_BOTH_REAL_SCREEN_METRIC_SLOTS_R3
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
import TOD6_OTHER_END_ACTUAL_C30R_THE_WRITTEN_IMMERSION_OF_EACH_ACTUAL_PHYSICAL_CORNER_FOOT_CHART_HAS_RANK_THREE_ON_A_FULL_OPEN_ROOM_AND_NULL_CLOCK_PAIRINGS_ON_ITS_REAL_CLOSED_HALF_R2
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][MeasurableSpace M][BorelSpace M]

/-- On a true ordinary portion of a mixed angular body, compare the actual
smooth spacelike edge with the original generator foot directly, without
differentiating the cut through a corner where its sheet may switch.
The clock contribution drops out of the ACTUAL metric in both slots.
The two-dimensional map thus has an invertible derivative and its inverse
is smooth; the result applies to both physical signs and to every marked
physical corner foot, independently of the other foot chosen. -/
theorem the_genuine_positive_screen_of_an_ordinary_two_parameter_piece_of_the_cut_gives_an_invertible_smooth_angle_change_and_preserves_the_full_physical_metric_in_either_actual_corner_foot
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{upper:Bool}{U:Set M}
    (A:D.ActualPhysicalFootChart upper U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=ℝ×ℝ;let I:=𝓘(ℝ,E)
    let face:=if upper then H.HplusClosed else H.HminusClosed
    ∀ᶠ u:M in 𝓝 p,∀(j:E→M)(x:E),j x=u→ContMDiffAt I STModel ∞ j x→
      (∀ᶠ y in 𝓝 x,j y∈closure U ∩ face)→
      (∀v:E,v≠0→0<H.g (j x) (mfderiv I STModel j x v) (mfderiv I STModel j x v))→
      let α:=fun y:E=>(A.read (j y)).1
      ContDiffAt ℝ ∞ α x ∧
      (∀v w:E,H.g (j x) (mfderiv I STModel j x v) (mfderiv I STModel j x w)=
         D.actualAngularLipMetric (α x) (fderiv ℝ α x v) (fderiv ℝ α x w)) ∧
      Bijective (fderiv ℝ α x) ∧ ∃F:OpenPartialHomeomorph E V,x∈F.source ∧ α x∈F.target ∧
        (∀z,F z=α z) ∧ F.symm (α x)=x ∧ ContDiffAt ℝ ∞ F.symm (α x):=by
  classical
  intro V E I face
  let O:=ball (0:V) A.width ×ˢ Iio A.width
  have atO:(0:V×ℝ)∈O:=⟨mem_ball_self A.positive_width,A.positive_width⟩
  have rd:Tendsto A.read (𝓝 p) (𝓝 0):=A.read_zero ▸ A.read_smooth.self_of_nhds.continuousAt.tendsto
  have oO:IsOpen O:=isOpen_ball.prod isOpen_Iio
  filter_upwards [A.read_smooth,rd.eventually A.flow_smooth,rd.eventually (oO.eventually_mem atO),eventually_eventually_nhds.mpr A.flow_read] with u read write bound right
  intro j x center physical side positive α
  let β:=fun y:E=>(A.read (j y)).2
  have atj:ContMDiffAt STModel 𝓘(ℝ,V×ℝ) ∞ A.read (j x):=center.symm ▸ read
  have coord:ContDiffAt ℝ ∞ (A.read∘j) x:=contMDiffAt_iff_contDiffAt.mp (atj.comp x physical)
  have ar:ContDiffAt ℝ ∞ α x:=coord.fst
  have br:ContDiffAt ℝ ∞ β x:=coord.snd
  have jt:Tendsto j (𝓝 x) (𝓝 u):=center ▸ physical.continuousAt.tendsto
  have germ:j=ᶠ[𝓝 x]fun y:E=>A.flow (α y,β y):=by
    filter_upwards [side,jt.eventually right] with y ys hv
    exact (hv ys.1 ys.2).1.symm
  have sb:=side.self_of_nhds
  have clock:0≤β x:=by
    change 0≤(A.read (j x)).2
    rw [center]
    exact ((right.self_of_nhds) (center ▸ sb.1) (center ▸ sb.2)).2
  have b: A.read (j x)∈O:=center.symm ▸ bound
  obtain ⟨zero,geom,_⟩:=A.true_metric (α x) b.1 (β x) ⟨clock,b.2.le⟩
  have fs:ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ A.flow (α x,β x):=by
    change ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ A.flow (A.read (j x))
    rw [center];exact write
  have cost:=H.two_genuine_sheet_parametrizations_that_match_after_an_actual_smooth_clock_shift_have_the_same_physical_screen_metric_under_their_angular_transition_without_differentiating_any_lipschitz_old_edge j A.flow α β x
       (ar.differentiableAt (by simp)) (br.differentiableAt (by simp)) (fs.mdifferentiableAt (by simp)) germ zero
  have iso(v w:E):H.g (j x) (mfderiv I STModel j x v) (mfderiv I STModel j x w)=
       D.actualAngularLipMetric (α x) (fderiv ℝ α x v) (fderiv ℝ α x w):=(cost v w).trans (geom _ _)
  let L:=fderiv ℝ α x
  have triv(v:E)(h:L v=0):v=0:=by
    by_contra vn
    have a:=positive v vn
    rw [iso] at a
    change 0<D.actualAngularLipMetric (α x) (L v) (L v) at a
    rw [h] at a
    have z:D.actualAngularLipMetric (α x) 0 0=0:=by
      have zz:=geom (0:V) (0:V)
      change H.g (A.flow (α x,β x)) (mfderiv 𝓘(ℝ,V×ℝ) STModel A.flow (α x,β x) 0) (mfderiv 𝓘(ℝ,V×ℝ) STModel A.flow (α x,β x) 0)=_ at zz
      rw [map_zero] at zz
      exact zz.symm.trans (map_zero _)
    exact (not_lt_of_ge (le_of_eq z)) a
  have inj:Injective L:=by
    intro v w eq
    apply sub_eq_zero.mp
    apply triv
    rw [map_sub,eq,sub_self]
  have dim:Module.finrank ℝ E=Module.finrank ℝ V:=by
    change Module.finrank ℝ (ℝ×ℝ)=Module.finrank ℝ (OriginalCornerTransversePlane D.axis)
    rw [original_corner_true_transverse_plane_finrank D.axis D.unit_axis];simp [Module.finrank_prod]
  have both:Bijective L:=⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp inj⟩
  let J: E≃L[ℝ]V:=(LinearEquiv.ofBijective L.toLinearMap both).toContinuousLinearEquiv
  have eq:J.toContinuousLinearMap=L:=ContinuousLinearMap.ext (fun _=>rfl)
  have fd:HasFDerivAt α J.toContinuousLinearMap x:=eq.symm ▸ (ar.differentiableAt (by simp)).hasFDerivAt
  let F:=ar.toOpenPartialHomeomorph α fd (by simp)
  have mem:x∈F.source:=ar.mem_toOpenPartialHomeomorph_source fd (by simp)
  exact ⟨ar,iso,both,F,mem,F.map_source mem,fun _=>rfl,F.left_inv mem,ar.to_localInverse fd (by simp)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_positive_screen_of_an_ordinary_two_parameter_piece_of_the_cut_gives_an_invertible_smooth_angle_change_and_preserves_the_full_physical_metric_in_either_actual_corner_foot
