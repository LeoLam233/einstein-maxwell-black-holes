import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_PRESELECTED_TRUE_ORDINARY_NULL_FOLIATION_ROOM_PAYS_ITS_AFFINE_COORDINATE_AND_ITS_REAL_MAXIMAL_RAY_INSTEAD_OF_SUBSTITUTING_ANOTHER_ROOM_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_VELOCITY_IN_THE_JOINT_AFFINE_CHART_AND_THE_REAL_FIXED_ANGLE_CURVE_OF_THE_SELECTED_ORDINARY_SHEET_ARE_THE_SAME_ORIGINAL_MAXIMAL_PHASE_ON_A_FULL_NEIGHBORHOOD_R4
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_OF_ONE_OPEN_TRUE_ORDINARY_NATIVE_NULL_SHEET_HAS_AN_ACTUAL_ORIENTED_OR_REVERSED_GENERATOR_GERM_OF_THE_SAME_PHYSICAL_CLOCK_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The position and the affine-parallel field are obtained from one and the same
maximal geodesic, not from an independently normalized normal. Time t in this
statement is the genuine affine parameter. The inverse r takes it back to the
original angular room and can thus read the actual old cut at arbitrary height. -/
theorem the_original_normalized_ordinary_room_has_a_fixed_regular_affine_strip_with_the_same_maximal_physical_phase_and_parallel_radical_everywhere
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p):
    let E:=OriginalOneSheetWidePlane;let e:=extChartAt STModel p
    let g:=coordTensor H.g p;let j:=fun y:E=>A.trueAffineExtendedRoom (y,0)
    let w:E:=(1,0);let v:=fun y:E=>fderiv ℝ j y w
    ∃(r a:E→ℝ)(ψ:(ℝ×ℝ)×ℝ→ℝ),
      let u:=fun z:E=>(ψ (z.2,z.1),z.2)
      let J:=j∘u;let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
      ContDiffAt ℝ ∞ ψ 0 ∧ ψ 0=0 ∧ (∀ᶠ y:ℝ×ℝ in 𝓝 0,r (0,y)=0 ∧ a (0,y)=1) ∧
      (∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z ∧ ψ (z.2,r z)=z.1) ∧
      ∀ᶠ z:E in 𝓝 0, r (u z)=z.1 ∧ 0<a (u z) ∧
        A.actualTimeAngleSweep (u z)∈H.HplusClosed ∧ J z∈e.target ∧
        ContDiffAt ℝ (1+1) J z ∧ ContDiffAt ℝ (1+1) K z ∧ K z≠0 ∧
        chartB g (J z) (K z) (K z)=0 ∧ fderiv ℝ J z w=K z ∧ normCutPullNabla g J K z w=0 ∧
        let seed:=phaseOut p (j (0,z.2),v (0,z.2))
        z.1∈H.originalCenteredAffineDomain seed ∧ H.originalCenteredAffinePhase seed z.1=phaseOut p (J z,K z):=by
  classical
  intro E e g j w v
  obtain ⟨r,a,ψ,_,_,ψs,ra,cal,right,left,d,dp,actual⟩:=
    H.the_same_preselected_ordinary_null_physical_room_has_its_own_joint_affine_clock_and_its_own_uniform_native_maximal_geodesic_from_the_original_metric p ord A
  let sw:=fun z:E=>(z.2,z.1)
  let u:=fun z:E=>(ψ (sw z),z.2)
  let J:=j∘u;let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
  let lift:=fun z:E=>(z,(0:ℝ))
  let n:=fun z:E=>A.actualTimeAngleSweep z
  let nv:=fun z:E=>velocity (fun t:ℝ=>n (t,z.2)) z.1
  let seed:=fun y:ℝ×ℝ=>phaseOut p (j (0,y),v (0,y))
  have ψ0:ψ 0=0:=by
    have r0:r (0:E)=0:=cal.self_of_nhds.1
    have h : ψ ((0:ℝ×ℝ),r (0:E))=(0:ℝ) := left.self_of_nhds
    rwa [r0] at h
  have ss:ContDiff ℝ ∞ sw:=contDiff_snd.prodMk contDiff_fst
  have st:Tendsto sw (𝓝 (0:E)) (𝓝 0):=ss.continuous.tendsto _
  have u₀:u 0=0:=Prod.ext ψ0 rfl
  have us:ContDiffAt ℝ ∞ u 0:=by
    have ps:ContDiffAt ℝ ∞ ψ (sw (0:E)):=ψs
    have inner : ContDiffAt ℝ ∞ sw (0:E) := ss.contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (ψ ∘ sw) (0:E) := ps.comp 0 inner
    exact hcomp.prodMk (contDiff_snd.contDiffAt (x:=(0:E)))
  have ut:Tendsto u (𝓝 (0:E)) (𝓝 0):=by simpa only [u₀] using us.continuousAt.tendsto
  have liftS:ContDiff ℝ ∞ lift:=contDiff_id.prodMk contDiff_const
  have liftT:Tendsto lift (𝓝 (0:E)) (𝓝 0):=liftS.continuous.tendsto _
  have box:=liftT.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have own:=A.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room ord
  have orient:=A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
  let bare:=fun z:E=>(z.1,(z.2,(0:ℝ)))
  have bt:Tendsto bare (𝓝 (0:E)) (𝓝 0):=(continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto 0
  have src:∀ᶠ z:E in 𝓝 0,n z∈H.HplusClosed ∧ j z∈e.target ∧ ContDiffAt ℝ ∞ j z ∧ ContDiffAt ℝ ∞ v z ∧
      v z≠0 ∧ chartB g (j z) (v z) (v z)=0:=by
    filter_upwards [box,own,orient,bt.eventually A.native_face] with z shape line sign face
    have js:ContDiffAt ℝ ∞ j z:=shape.2.2.1.comp z liftS.contDiffAt
    have vs:ContDiffAt ℝ ∞ v z:=(js.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have wr:phaseIn p (n z,nv z)=(j z,v z):=(congrArg (phaseIn p) line.symm).trans (phaseIn_out p shape.1)
    have col:chartForward p (n z) (nv z)=v z:=congrArg Prod.snd wr
    have data:H.g (n z) (nv z) (nv z)=0 ∧ nv z≠0:=by
      rcases sign with pos|neg
      · refine ⟨pos.1,?_⟩
        intro h
        have f : H.g (n z) (nv z) (H.timeDirection (n z)) < 0 := pos.2.1
        rw [h,map_zero,zero_apply] at f
        exact lt_irrefl _ f
      · constructor
        · simpa only [map_neg,neg_apply,neg_neg] using neg.1
        · intro h
          have f : H.g (n z) (-(nv z)) (H.timeDirection (n z)) < 0 := neg.2.1
          rw [h,neg_zero,map_zero,zero_apply] at f
          exact lt_irrefl _ f
    have t:n z∈e.source:=shape.2.1
    refine ⟨face.2.1.mpr rfl,shape.1,js,vs,?_,?_⟩
    · intro h
      have b:=congrArg (chartBackward p (n z)) (col.trans h)
      rw [chartBackward_forward p _ t,map_zero] at b;exact data.2 b
    · change chartB (coordTensor H.g p) (e (n z)) (v z) (v z)=0
      rw [←col,ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents H.g p (n z) t,chartBackward_forward p _ t]
      exact data.1
  let c:=fun (y:ℝ×ℝ)(t:ℝ)=>phaseOut p (J (t,y),K (t,y))
  have along:∀ᶠ z:E in 𝓝 0,z.1∈H.originalCenteredAffineDomain (seed z.2) ∧ H.originalCenteredAffinePhase (seed z.2) z.1=c z.2 z.1:=by
    filter_upwards [Metric.ball_mem_nhds (0:E) dp] with z hz
    have zz : dist z (0:E)<d := hz
    rw [dist_zero_right] at zz
    have h:max ‖z.1‖ ‖z.2‖<d:=zz
    exact actual z.2 (lt_of_le_of_lt (le_max_right _ _) h) z.1
      (abs_lt.mp (show |z.1|<d from lt_of_le_of_lt (le_max_left _ _) h))
  refine ⟨r,a,ψ,ψs,ψ0,cal,(ra.and left).mono (fun _ h=>⟨h.1.1,h.1.2,h.2⟩),?_⟩
  have uc:∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ (1+1) u z:=(us.of_le (show (1+1:WithTop ENat)≤∞ by simp)).eventually (by decide)
  have targets:∀ᶠ z:E in 𝓝 0,J z∈e.target:=(ut.eventually src).mono fun _ h=>h.2.1
  have raw:∀ᶠ z:E in 𝓝 0,phaseIn p (c z.2 z.1)=(J z,K z):=targets.mono (fun _ h=>phaseIn_out p h)
  filter_upwards [st.eventually right,ut.eventually src,ut.eventually ra,uc,along,eventually_eventually_nhds.mpr along,
    raw,eventually_eventually_nhds.mpr raw] with z rev source rates ur phase phnear atpt around
  obtain ⟨fc,hp,dj,dv,vn,nul⟩:=source
  have ar:ContDiffAt ℝ (1+1) (a∘u) z:=(rates.2.of_le (by simp)).comp z ur
  have Js:ContDiffAt ℝ (1+1) J z:=(dj.of_le (by simp)).comp z ur
  have Ks:ContDiffAt ℝ (1+1) K z:=(ar.inv rev.2.ne').smul ((dv.of_le (by simp)).comp z ur)
  have nz:K z≠0:=smul_ne_zero (inv_ne_zero rev.2.ne') vn
  have kn:chartB g (J z) (K z) (K z)=0:=by
    change chartB g (j (u z)) ((a (u z))⁻¹ • v (u z)) ((a (u z))⁻¹ • v (u z))=0
    let P:=chartB g (j (u z))
    let c:ℝ:=(a (u z))⁻¹
    let w₀:=v (u z)
    have l : P (c • w₀) = c • P w₀ := P.map_smul c w₀
    change P (c • w₀) (c • w₀)=0
    rw [l]
    change c • (P w₀ (c • w₀))=0
    have l' : P w₀ (c • w₀) = c • P w₀ w₀ := (P w₀).map_smul c w₀
    rw [l']
    change c • (c • chartB g (j (u z)) (v (u z)) (v (u z)))=0
    rw [nul,smul_zero,smul_zero]
  let h:=fun t:ℝ=>(t,z.2)
  have dh:HasDerivAt h w z.1:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2)
  have ht:Tendsto h (𝓝 z.1) (𝓝 z):=dh.continuousAt.tendsto
  let C:=H.originalCenteredAffinePhase (seed z.2)
  have realGeo:H.GeoAt C z.1:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (seed z.2)).2.2.2.2 _ phase.1
  have localEq:c z.2=ᶠ[𝓝 z.1] C:=(ht.eventually phnear).mono (fun _ t=>t.2.symm)
  have real':H.GeoAt (c z.2) z.1:=realGeo.congr localEq
  have data:=real'.read p (e.map_target hp)
  have read:(fun t:ℝ=>(J (h t),K (h t)))=ᶠ[𝓝 z.1] phaseIn p∘c z.2:=(ht.eventually around).mono (fun _ eq=>eq.symm)
  rw [atpt] at data
  have written:=data.congr_of_eventuallyEq read
  let C₁:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let C₂:=ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  have one : HasDerivAt (fun t:ℝ=>J (h t)) (K z) z.1 :=
    C₁.hasFDerivAt.comp_hasDerivAt z.1 written
  have two : HasDerivAt (fun t:ℝ=>K (h t)) ((geodesicField (coordTensor H.g p) (J z,K z)).2) z.1 :=
    C₂.hasFDerivAt.comp_hasDerivAt z.1 written
  have vel:fderiv ℝ J z w=K z:=
    ((Js.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.1 dh).unique one
  have Kder : HasFDerivAt K (fderiv ℝ K z) (h z.1) :=
    (Ks.differentiableAt (by norm_num)).hasFDerivAt
  have Kv : HasDerivAt (K∘h) (fderiv ℝ K z w) z.1 := Kder.comp_hasDerivAt z.1 dh
  have Raw : fderiv ℝ K z w = (geodesicField (coordTensor H.g p) (J z,K z)).2 := Kv.unique two
  have acc:fderiv ℝ K z w= -chartGamma g (J z) (K z) (K z):=
    Raw.trans (chartGamma_geodesic _ _ _)
  refine ⟨rev.1,rev.2,fc,hp,Js,Ks,nz,kn,vel,?_,phase⟩
  change fderiv ℝ K z w+chartGamma g (J z) (fderiv ℝ J z w) (K z)=0
  rw [acc,vel,neg_add_cancel]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_normalized_ordinary_room_has_a_fixed_regular_affine_strip_with_the_same_maximal_physical_phase_and_parallel_radical_everywhere
