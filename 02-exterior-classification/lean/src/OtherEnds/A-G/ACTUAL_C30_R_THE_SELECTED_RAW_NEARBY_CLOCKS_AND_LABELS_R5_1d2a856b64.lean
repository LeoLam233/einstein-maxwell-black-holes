import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_PRESELECTED_TRUE_ORDINARY_NULL_FOLIATION_ROOM_PAYS_ITS_AFFINE_COORDINATE_AND_ITS_REAL_MAXIMAL_RAY_INSTEAD_OF_SUBSTITUTING_ANOTHER_ROOM_R5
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

theorem ClassificationInput.the_same_preselected_ordinary_horizon_room_reads_every_actual_nearby_native_clock_on_its_true_signed_affine_ray_with_a_joint_smooth_parameter_and_reciprocal_positive_native_speed
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p):
    let j:=fun z:OriginalOneSheetWidePlane=>A.trueAffineExtendedRoom (z,0)
    let W:OriginalOneSheetWidePlane:=(1,0);let v:=fun z:OriginalOneSheetWidePlane=>fderiv ℝ j z W
    let Z:=fun z:OriginalOneSheetWidePlane=>phaseOut p (j z,v z)
    ∃r a:OriginalOneSheetWidePlane→ℝ,ContDiffAt ℝ ∞ r 0 ∧ ContDiffAt ℝ ∞ a 0 ∧
      (∀ᶠ y in 𝓝 (0:ℝ×ℝ),r (0,y)=0 ∧ a (0,y)=1) ∧
      (∀ᶠ z in 𝓝 (0:OriginalOneSheetWidePlane),ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 (0:OriginalOneSheetWidePlane),0<a z ∧ r z∈H.originalCenteredAffineDomain (Z (0,z.2)) ∧
        H.originalCenteredAffinePhase (Z (0,z.2)) (r z)=phaseScale (a z)⁻¹ (Z z):=by
  intro j W v Z
  obtain ⟨r,a,ψ,rc,ac,_,nearsmooth,cal,right,left,d,dp,native⟩:=H.the_same_preselected_ordinary_null_physical_room_has_its_own_joint_affine_clock_and_its_own_uniform_native_maximal_geodesic_from_the_original_metric p ord A
  have r0:r (0:OriginalOneSheetWidePlane)=0:=cal.self_of_nhds.1
  let F:=fun z:OriginalOneSheetWidePlane=>(z.2,r z)
  have fc:ContinuousAt F 0:=continuousAt_snd.prodMk rc.continuousAt
  have f0:F 0=0:=Prod.ext rfl r0
  have ft:Tendsto F (𝓝 0) (𝓝 0):=f0 ▸ fc.tendsto
  have rt:Tendsto r (𝓝 0) (𝓝 0):=r0 ▸ rc.continuousAt.tendsto
  have tt:Tendsto (fun z:OriginalOneSheetWidePlane=>z.2) (𝓝 0) (𝓝 0):=continuousAt_snd.tendsto
  have width:∀ᶠ y in 𝓝 (0:ℝ×ℝ),‖y‖<d:=by simpa only [Metric.mem_ball,dist_zero_right] using isOpen_ball.eventually_mem (mem_ball_self dp: (0:ℝ×ℝ)∈ball 0 d)
  refine ⟨r,a,rc,ac,cal,nearsmooth,?_⟩
  filter_upwards [ft.eventually right,left,tt.eventually width,rt (Ioo_mem_nhds (neg_lt_zero.mpr dp) dp)] with z pr inv yw rwid
  have ip:ψ (z.2,r z)=z.1:=inv
  have pos:0<a z:=by simpa only [F,ip,Prod.mk.eta] using pr.2
  obtain ⟨dom,fit⟩:=native z.2 yw (r z) rwid
  refine ⟨pos,dom,fit.trans ?_⟩
  rw [ip]
  apply Prod.ext
  · rfl
  · change (mfderiv STModel STModel (extChartAt STModel p).symm (j z)) ((a z)⁻¹ • v z)=
      (a z)⁻¹ • ((mfderiv STModel STModel (extChartAt STModel p).symm (j z)) (v z))
    exact map_smul _ _ _
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_preselected_ordinary_horizon_room_reads_every_actual_nearby_native_clock_on_its_true_signed_affine_ray_with_a_joint_smooth_parameter_and_reciprocal_positive_native_speed
