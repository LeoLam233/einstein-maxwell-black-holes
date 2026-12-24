import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_ORDINARY_HORIZON_EVENT_HAS_ITS_OWN_SMOOTH_PHYSICAL_NONAFFINITY_ON_ONE_FIXED_OPEN_NULL_ROOM_AND_NO_UNKNOWN_AFFINE_CLOCK_IS_REQUIRED_R10
import TOD6_OTHER_END_ACTUAL_C30R_ONE_FIXED_OPEN_PHYSICAL_NONAFFINE_SHEET_OWNS_ALL_ORDERS_OF_BOTH_GENUINE_AFFINE_CLOCK_FUNCTIONS_THROUGHOUT_THE_OPEN_NEIGHBORHOOD_USED_BY_THE_ORIGINAL_GEODESIC_R3
import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_JOINT_LOCAL_AFFINE_PATCH_RESTRICTS_TO_THE_ORIGINAL_MAXIMAL_SIGNED_PHYSICAL_PHASE_FOR_ALL_LABELS_ON_ONE_COMMON_OPEN_TIME_AND_ANGLE_WINDOW_R4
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

theorem ClassificationInput.the_same_preselected_ordinary_null_physical_room_has_its_own_joint_affine_clock_and_its_own_uniform_native_maximal_geodesic_from_the_original_metric
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ord:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p):
      let j:=fun z:OriginalOneSheetWidePlane=>A.trueAffineExtendedRoom (z,0)
      let W:OriginalOneSheetWidePlane:=(1,0)
      let v:=fun z:OriginalOneSheetWidePlane=>fderiv ℝ j z W
      ∃ (r a:OriginalOneSheetWidePlane→ℝ) (ψ:(ℝ×ℝ)×ℝ→ℝ),
        ContDiffAt ℝ ∞ r 0 ∧ ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
        (∀ᶠ z in 𝓝 (0:OriginalOneSheetWidePlane),ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z) ∧
        (∀ᶠ y in 𝓝 (0:ℝ×ℝ),r (0,y)=0 ∧ a (0,y)=1) ∧
        (∀ᶠ s in 𝓝 (0:(ℝ×ℝ)×ℝ),r (ψ s,s.1)=s.2 ∧ 0<a (ψ s,s.1)) ∧
        (∀ᶠ z in 𝓝 (0:OriginalOneSheetWidePlane),ψ (z.2,r z)=z.1) ∧
        ∃d>0,∀y:ℝ×ℝ,‖y‖<d→∀t∈Ioo (-d) d,
          let z:=phaseOut p (j (0,y),v (0,y))
          t∈H.originalCenteredAffineDomain z ∧ H.originalCenteredAffinePhase z t=
           phaseOut p (j (ψ (y,t),y),(a (ψ (y,t),y))⁻¹ • v (ψ (y,t),y)):=by
  intro j W v
  let G:=coordTensor H.g p
  obtain ⟨κ,near⟩:=A.the_original_ordinary_physical_room_produces_the_actual_smooth_nonaffinity_of_its_own_clock_at_every_point_of_one_fixed_open_neighborhood ord
  have jets:∀ᶠ z in 𝓝 (0:OriginalOneSheetWidePlane),j z∈(extChartAt STModel p).target ∧
        HasDerivAt (fun t=>j (t,z.2)) (v z) z.1 ∧
        HasDerivAt (fun t=>v (t,z.2)) (κ z • v z-chartGamma G (j z) (v z) (v z)) z.1:=by
    filter_upwards [near] with z hz
    obtain ⟨_,pre,reg,fit⟩:=hz
    have dl:HasDerivAt (fun t:ℝ=>(t,z.2)) W z.1:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2)
    have d₁:DifferentiableAt ℝ j z:=reg.differentiableAt (by simp)
    have d₂:DifferentiableAt ℝ (fderiv ℝ j) z:=(reg.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
    have h:HasDerivAt (fun t=>v (t,z.2)) (fderiv ℝ (fderiv ℝ j) z W W) z.1:=by
      simpa only [Function.comp_apply,map_zero,add_zero] using (d₂.hasFDerivAt.comp_hasDerivAt z.1 dl).clm_apply (hasDerivAt_const z.1 W)
    have e:fderiv ℝ (fderiv ℝ j) z W W+chartGamma G (j z) (v z) (v z)=κ z • v z:=
      (immersionSecond_apply G j z W W).symm.trans ((immersionSecond_diagonal G j z W).trans pre)
    have d:HasDerivAt (j∘(fun t:ℝ=>(t,z.2))) (fderiv ℝ j (z.1,z.2) W) z.1:=d₁.hasFDerivAt.comp_hasDerivAt z.1 dl
    exact ⟨fit,d,h.congr_deriv (eq_sub_iff_add_eq.mpr e)⟩
  obtain ⟨r,a,ψ,rc,ac,pc,nearsmooth,cal,right,left,geo⟩:=
    H.the_actual_clock_and_rate_of_the_native_geodesic_are_jointly_smooth_at_every_point_of_one_common_open_room_not_merely_at_its_center p j v κ (near.mono fun _ k=>k.1) jets
  let c:=fun y:(ℝ×ℝ)=>fun t:ℝ=>phaseOut p (j (ψ (y,t),y),(a (ψ (y,t),y))⁻¹ • v (ψ (y,t),y))
  let Z:=fun y:(ℝ×ℝ)=>phaseOut p (j (0,y),v (0,y))
  have embed:Tendsto (fun y:ℝ×ℝ=>((0:ℝ),y)) (𝓝 0) (𝓝 0):=(continuous_const.prodMk continuous_id).continuousAt.tendsto
  have start:∀ᶠ y in 𝓝 (0:ℝ×ℝ),c y 0=Z y:=by
    filter_upwards [cal,embed.eventually left] with y h l
    have zero:ψ (y,0)=0:=by simpa only [h.1] using l
    change phaseOut p (j (ψ (y,0),y),(a (ψ (y,0),y))⁻¹ • v (ψ (y,0),y))=_
    rw [zero,h.2,inv_one,one_smul]
  exact ⟨r,a,ψ,rc,ac,pc,nearsmooth,cal,right.and (geo.mono fun _ h=>h.1),left,
     H.a_joint_original_geodesic_phase_on_a_screen_germ_owns_one_uniform_signed_window_of_its_actual_maximal_generator_at_every_one_of_those_labels c Z start (geo.mono (fun _ h=>h.2))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_preselected_ordinary_null_physical_room_has_its_own_joint_affine_clock_and_its_own_uniform_native_maximal_geodesic_from_the_original_metric
