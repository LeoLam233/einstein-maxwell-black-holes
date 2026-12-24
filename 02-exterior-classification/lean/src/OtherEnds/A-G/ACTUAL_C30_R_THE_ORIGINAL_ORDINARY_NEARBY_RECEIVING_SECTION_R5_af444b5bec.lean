import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_STATIONARY_MOTION_IN_THE_SAME_ORDINARY_ROOM_HAS_A_JOINTLY_SMOOTH_NATIVE_TIME_READING_WITH_POSITIVE_VERTICAL_SPEED_AND_EXACTLY_UNCHANGED_ANGULAR_READING_ALONG_THE_SOURCE_LEAF_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_VELOCITY_IN_THE_JOINT_AFFINE_CHART_AND_THE_REAL_FIXED_ANGLE_CURVE_OF_THE_SELECTED_ORDINARY_SHEET_ARE_THE_SAME_ORIGINAL_MAXIMAL_PHASE_ON_A_FULL_NEIGHBORHOOD_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_SELECTED_RAW_ORDINARY_FOLIATION_COORDINATES_THEMSELVES_READ_THE_MAXIMAL_AFFINE_PARAMETER_AND_ITS_PHYSICAL_PHASE_SMOOTHLY_AT_ALL_NEARBY_CLOCKS_AND_LABELS_R5
import TOD6_OTHER_END_ACTUAL_C30R_ANY_TWO_READINGS_ON_ITS_ORIGINAL_SIGNED_GEODESIC_REBASE_TO_THE_EXACT_PHYSICAL_AFFINE_DIFFERENCE_AND_THE_RATIO_OF_THE_TWO_TRUE_VELOCITY_MULTIPLIERS
import TOD6_OTHER_END_ACTUAL_C30R_THE_STATIONARY_ACTION_OF_THE_ORIGINAL_LORENTZ_METRIC_IS_A_TRUE_GROUP_ON_ORIGINAL_TANGENT_PHASES_AND_COMMUTES_WITH_POSITIVE_VELOCITY_SCALING
import TOD6_HORIZON_GENERATOR_ORIGINAL_NORMALIZED_ACTUAL_ORBIT_R3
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

open ClassificationInput
namespace OriginalNormalizedSmoothNullLeafRoom
theorem the_velocity_of_the_same_true_stationary_translate_in_an_original_ordinary_room_is_its_own_strictly_positive_native_clock_speed_times_the_actual_receiving_written_phase
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let E:=OriginalOneSheetWidePlane;let D:=E×ℝ;let J:=A.actualTimeAngleSweep
    let j:=fun v:E=>A.trueAffineExtendedRoom (v,0)
    let Z:=fun v:E=>phaseOut p (j v,fderiv ℝ j v (1,0))
    let src:=fun z:D=>(z.2,z.1.2)
    let Q:=fun z:D=>H.flow.eval z.1.1 (J (src z))
    let read:=A.read∘Q;let h:=fun z:D=>(read z).1
    let P:=fun e:E=>(A.read (H.flow.eval e.1 (J (0,e.2)))).2.1
    let dst:=fun z:D=>(h z,P z.1);let b:=fun z:D=>fderiv ℝ h z ((0:E),1)
    dst 0=0 ∧ b 0=1 ∧ ContDiffAt ℝ ∞ dst 0 ∧
      ∀ᶠ z:D in 𝓝 0,0<b z ∧ ContDiffAt ℝ ∞ b z ∧
          H.stationaryPhase z.1.1 (Z (src z))=phaseScale (b z) (Z (dst z)):=by
  intro E D J j Z src Q read h P dst b
  obtain ⟨unit,g⟩:=A.the_same_ordinary_source_and_target_parameter_room_read_the_full_original_stationary_transport_with_a_smooth_positive_real_clock_multiplier_from_its_identity_time_not_a_choice_of_orientation_of_the_observer
  have trueData:∀ᶠ z:D in 𝓝 0,ContDiffAt ℝ ∞ read z ∧ ContDiffAt ℝ ∞ b z ∧ 0<b z ∧
      read z=(h z,(P z.1,0)) ∧ A.toPhysical (read z)=Q z:=g
  have center:J 0=p:=A.to_zero
  have Q0:Q 0=p:=by change H.flow.eval 0 (J 0)=p;rw [H.flow.zero,center]
  have r0:read 0=0:=by change A.read (Q 0)=0;rw [Q0,A.read_center]
  have dstR:dst=ᶠ[𝓝 (0:D)]fun z=>((read z).1,(read z).2.1):=by
    filter_upwards [trueData] with z f
    exact Prod.ext rfl (congrArg (fun u:OriginalGeneratorTubeParameters=>u.2.1) f.2.2.2.1).symm
  have d0:dst 0=0:=(dstR.self_of_nhds).trans (congrArg (fun q:OriginalGeneratorTubeParameters=>(q.1,q.2.1)) r0)
  have s0:=trueData.self_of_nhds.1
  have ds:ContDiffAt ℝ ∞ dst 0:=(s0.fst.prodMk s0.snd.fst).congr_of_eventuallyEq dstR
  have dst0:Tendsto dst (𝓝 0) (𝓝 (0:E)):=d0 ▸ ds.continuousAt.tendsto
  have src0:Tendsto src (𝓝 0) (𝓝 (0:E)):=((continuous_snd).prodMk (continuous_snd.comp continuous_fst)).tendsto (0:D)
  have native:=A.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room ord
  have jet:=A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord
  have written:∀ᶠ z:D in 𝓝 0,J (dst z)=Q z:=by
    filter_upwards [trueData] with z f
    have atEvent:=f.2.2.2.2
    rw [f.2.2.2.1] at atEvent
    exact atEvent
  refine ⟨d0,unit,ds,?_⟩
  filter_upwards [trueData,src0.eventually native,dst0.eventually native,src0.eventually jet,dst0.eventually jet,
     written,eventually_eventually_nhds.mpr written] with z f sn en sj ej ev around
  refine ⟨f.2.2.1,f.2.1,?_⟩
  let t:=z.2;let y:=z.1.2;let s:=z.1.1;let Y:=P z.1
  let c:=fun u:ℝ=>J (u,y);let d:=fun u:ℝ=>J (u,Y)
  let ψ:=fun u:ℝ=>h (z.1,u)
  let φ:=H.flow.eval s
  have dsrc:MDifferentiableAt RModel STModel c t:=by
    let i:ℝ→E:=fun u=>(u,y)
    have di:MDifferentiableAt RModel 𝓘(ℝ,E) i t:=mdifferentiableAt_iff_differentiableAt.mpr ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)).differentiableAt
    have jd:MDifferentiableAt 𝓘(ℝ,E) STModel J (i t):=sj.1.mdifferentiableAt (by simp)
    exact jd.comp (f:=i) (g:=J) t di
  have ddst:MDifferentiableAt RModel STModel d (ψ t):=by
    let i:ℝ→E:=fun u=>(u,Y)
    have di:MDifferentiableAt RModel 𝓘(ℝ,E) i (ψ t):=mdifferentiableAt_iff_differentiableAt.mpr ((hasDerivAt_id' (ψ t)).prodMk (hasDerivAt_const (ψ t) Y)).differentiableAt
    have jd:MDifferentiableAt 𝓘(ℝ,E) STModel J (i (ψ t)):=ej.1.mdifferentiableAt (by simp)
    exact jd.comp (f:=i) (g:=J) (ψ t) di
  have hreg:ContDiffAt ℝ ∞ h z:=f.1.fst
  let I:ℝ→D:=fun u=>(z.1,u)
  have dI:HasDerivAt I ((0:E),1) t:=(hasDerivAt_const t z.1).prodMk (hasDerivAt_id' t)
  have hjet:HasFDerivAt h (fderiv ℝ h z) (I t):=(hreg.differentiableAt (by simp)).hasFDerivAt
  have dspeed:HasDerivAt ψ (b z) t:=hjet.comp_hasDerivAt t dI
  have line:Tendsto (fun u:ℝ=>(z.1,u)) (𝓝 t) (𝓝 z):=(continuous_const.prodMk continuous_id).tendsto t
  have both:d ∘ ψ=ᶠ[𝓝 t] φ ∘ c:=line.eventually around
  have comp:velocity (φ∘c) t=H.framePush s (c t) (velocity c t):=by
    unfold velocity;rw [mfderiv_comp t ((H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)) dsrc];rfl
  have vc:velocity (d∘ψ) t=velocity (φ∘c) t:=DFunLike.congr_fun (both.mfderiv_eq (I:=RModel) (I':=STModel)) (1:ℝ)
  have dir: H.framePush s (c t) (velocity c t)=b z • velocity d (ψ t):=
    comp.symm.trans (vc.symm.trans (horizon_actual_velocity_reparametrization d ψ t (b z) ddst dspeed))
  change H.stationaryPhase s (Z (src z))=phaseScale (b z) (Z (dst z))
  have sNative:Z (src z)=(c t,velocity c t):=sn
  have tNative:Z (dst z)=(d (ψ t),velocity d (ψ t)):=en
  rw [sNative,tNative]
  exact Prod.ext ev.symm dir

theorem the_real_affine_flight_from_any_stationary_transported_native_ordinary_phase_to_an_arbitrary_nearby_recut_on_its_receiving_ray_has_jointly_smooth_signed_time_and_positive_speed_without_a_separate_transport_law
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let E:=OriginalOneSheetWidePlane;let D:=E×ℝ;let X:=D×ℝ;let J:=A.actualTimeAngleSweep
    let j:=fun v:E=>A.trueAffineExtendedRoom (v,0)
    let Z:=fun v:E=>phaseOut p (j v,fderiv ℝ j v (1,0))
    let P:=fun e:E=>(A.read (H.flow.eval e.1 (J (0,e.2)))).2.1
    let u:=fun x:X=>H.stationaryPhase x.1.1.1 (Z (x.1.2,x.1.1.2))
    let w:=fun x:X=>Z (x.2,P x.1.1)
    ∃τ d:X→ℝ,ContDiffAt ℝ ∞ τ 0 ∧ ContDiffAt ℝ ∞ d 0 ∧
      ∀ᶠ x:X in 𝓝 0,0<d x ∧ τ x∈H.originalCenteredAffineDomain (u x) ∧
        H.originalCenteredAffinePhase (u x) (τ x)=phaseScale (d x) (w x):=by
  intro E D X J j Z P u w
  let src:=fun z:D=>(z.2,z.1.2)
  let h:=fun z:D=>(A.read (H.flow.eval z.1.1 (J (src z)))).1
  let B:=fun z:D=>fderiv ℝ h z ((0:E),1)
  let dst:=fun z:D=>(h z,P z.1)
  obtain ⟨ao,bo,ds,trans⟩:=A.the_velocity_of_the_same_true_stationary_translate_in_an_original_ordinary_room_is_its_own_strictly_positive_native_clock_speed_times_the_actual_receiving_written_phase ord
  let a:=fun x:X=>dst x.1;let v:=fun x:X=>(x.2,(dst x.1).2)
  have a0:a 0=0:=ao
  have atOrigin:dst (0:D)=(0:E):=ao
  have angularZero:(dst (0:D)).2=(0:E).2:=congrArg Prod.snd atOrigin
  have v0:v 0=0:=by
    change ((0:ℝ),(dst (0:D)).2)=(0,(0:E).2)
    rw [angularZero]
  have atDerivative:ContDiffAt ℝ ∞ dst (0:D):=ds
  have projection:ContDiffAt ℝ ∞ (Prod.fst:X→D) (0:X):=contDiff_fst.contDiffAt
  have sa:ContDiffAt ℝ ∞ a 0:=atDerivative.comp (f:=(Prod.fst:X→D)) (g:=dst) (0:X) projection
  have sv:ContDiffAt ℝ ∞ v 0:=contDiff_snd.contDiffAt.prodMk sa.snd
  have aa:Tendsto a (𝓝 0) (𝓝 (0:E)):=a0 ▸ sa.continuousAt.tendsto
  have vv:Tendsto v (𝓝 0) (𝓝 (0:E)):=v0 ▸ sv.continuousAt.tendsto
  have ff:Tendsto (fun x:X=>x.1) (𝓝 0) (𝓝 (0:D)):=continuous_fst.tendsto _
  obtain ⟨r,m,rc,mc,_,_,aff⟩:=H.the_same_preselected_ordinary_horizon_room_reads_every_actual_nearby_native_clock_on_its_true_signed_affine_ray_with_a_joint_smooth_parameter_and_reciprocal_positive_native_speed p ord A
  let α:=fun x:X=>(m (a x))⁻¹/(B x.1);let β:=fun x:X=>(m (v x))⁻¹
  have mpos:0<m 0:=aff.self_of_nhds.1
  have ma:ContDiffAt ℝ ∞ (m ∘ a) 0:=(show ContDiffAt ℝ ∞ m (a 0) from a0.symm ▸ mc).comp 0 sa
  have mv:ContDiffAt ℝ ∞ (m ∘ v) 0:=(show ContDiffAt ℝ ∞ m (v 0) from v0.symm ▸ mc).comp 0 sv
  have ra:ContDiffAt ℝ ∞ (r ∘ a) 0:=(show ContDiffAt ℝ ∞ r (a 0) from a0.symm ▸ rc).comp 0 sa
  have rv:ContDiffAt ℝ ∞ (r ∘ v) 0:=(show ContDiffAt ℝ ∞ r (v 0) from v0.symm ▸ rc).comp 0 sv
  have nz:m (a 0)≠0:=a0.symm ▸ mpos.ne'
  have nv:m (v 0)≠0:=v0.symm ▸ mpos.ne'
  have sb:ContDiffAt ℝ ∞ B (0:D):=trans.self_of_nhds.2.1
  have bn:B (0:D)≠0:=(show 0<B (0:D) from trans.self_of_nhds.1).ne'
  have baseData:ContDiffAt ℝ ∞ (B ∘ (Prod.fst:X→D)) (0:X):=sb.comp (g:=B) (f:=(Prod.fst:X→D)) (0:X) projection
  have ab:ContDiffAt ℝ ∞ α 0:=(ma.inv nz).div baseData bn
  have bb:ContDiffAt ℝ ∞ β 0:=mv.inv nv
  have na:α 0≠0:=div_ne_zero (inv_ne_zero nz) bn
  refine ⟨fun x=>(r (v x)-r (a x))*α x,fun x=>β x/α x,(rv.sub ra).mul ab,bb.div ab na,?_⟩
  filter_upwards [aa.eventually aff,vv.eventually aff,ff.eventually trans] with x asel vsel tr
  have up:u x=phaseScale (B x.1) (Z (a x)):=tr.2.2
  have price: H.originalCenteredAffinePhase (Z (0,(a x).2)) (r (a x))=phaseScale (α x) (u x):=by
    rw [up,asel.2.2]
    apply Prod.ext
    · rfl
    · change (m (a x))⁻¹ • (Z (a x)).2=α x • (B x.1 • (Z (a x)).2)
      rw [smul_smul,show α x * B x.1=(m (a x))⁻¹ from div_mul_cancel₀ _ tr.1.ne']
  have result:=H.two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks
    (Z (0,(a x).2)) (u x) (w x) (r (a x)) (r (v x)) (α x) (β x)
    asel.2.1 vsel.2.1 (div_pos (inv_pos.mpr asel.1) tr.1) (inv_pos.mpr vsel.1) price vsel.2.2
  exact ⟨result.2.1,result.1,result.2.2⟩
end OriginalNormalizedSmoothNullLeafRoom
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_real_affine_flight_from_any_stationary_transported_native_ordinary_phase_to_an_arbitrary_nearby_recut_on_its_receiving_ray_has_jointly_smooth_signed_time_and_positive_speed_without_a_separate_transport_law
