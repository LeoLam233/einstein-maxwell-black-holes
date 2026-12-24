import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_AMBIENT_SPACELIKE_FINITE_FACE_CUTS_EVERY_TRUE_NULL_FOLIATION_IN_ONE_SMOOTH_PHYSICAL_CLOCK_GRAPH_IN_ITS_OWN_SCREEN
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_LABEL_SYSTEM_OF_AN_ORDINARY_NULL_SHEET_GIVES_A_SMOOTH_HEIGHT_OF_THE_TRUE_OLD_SPACELIKE_SECTION_AT_EVERY_REAL_INTERSECTION_OF_THE_SAME_NATIVE_ROOM_R5
import TOD6_OTHER_END_ACTUAL_TRUE_POINTWISE_SMOOTH_TRANSVERSE_CUT_READINGS_ON_THE_SAME_LOCAL_SECTION_JOIN_TO_FULL_SMOOTHNESS_OF_ONE_ACTUAL_HEIGHT_FUNCTION_ON_A_FIXED_OPEN_SCREEN_NEIGHBORHOOD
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

theorem ClassificationInput.every_ordinary_point_of_an_actual_spacelike_finite_section_has_one_smooth_clock_over_the_same_two_physical_generator_labels_and_reconstructs_all_points_of_its_actual_closed_horizon_face
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ordinary:p∈H.Hplus) (K:Set M) (kp:p∈K)
    (paid:∀ᶠ q in 𝓝 p,q∈K→∃ρ:M→ℝ,ContMDiffAt STModel RModel ∞ ρ q ∧ ρ q=0 ∧
        (∀ᶠ x in 𝓝 q,ρ x=0↔x∈K) ∧ ∀v:TVec q,v≠0→mfderiv STModel RModel ρ q v=0→0<H.g q v v):
    ∃A:OriginalNormalizedSmoothNullLeafRoom H p,∃h:(ℝ×ℝ)→ℝ,
      let Q:=fun y:ℝ×ℝ=>A.toPhysical (h y,(y,0))
      h 0=0 ∧ Q 0=p ∧
        (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ h y ∧ ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ Q y ∧
          Q y∈K ∧ Q y∈H.HplusClosed ∧ A.read (Q y)=(h y,(y,0))) ∧
        (∀ᶠ v in 𝓝 p,v∈K→v∈H.HplusClosed→Q (A.read v).2.1=v):=by
  obtain ⟨A⟩:=H.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric p ordinary
  let C:=fun u:(ℝ×ℝ)×ℝ=>A.toPhysical (u.2,(u.1,0))
  let S₀:=C ⁻¹' K
  have c0:C 0=p:=A.to_zero
  let i:=fun u:(ℝ×ℝ)×ℝ=>(show OriginalGeneratorTubeParameters from (u.2,(u.1,0)))
  have ins:ContDiff ℝ ∞ i:=contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  have it:Tendsto i (𝓝 0) (𝓝 0):=ins.continuous.tendsto _
  have ism(u:(ℝ×ℝ)×ℝ):ContMDiffAt 𝓘(ℝ,(ℝ×ℝ)×ℝ) 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ i u:=contMDiffAt_iff_contDiffAt.mpr ins.contDiffAt
  have first:ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel ∞ A.toPhysical (i 0):=A.smooth_to.self_of_nhds
  have cr:ContMDiffAt 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel ∞ C 0:=first.comp (0:(ℝ×ℝ)×ℝ) (ism 0)
  have ct:Tendsto C (𝓝 0) (𝓝 p):=by simpa only [c0] using cr.continuousAt.tendsto
  have whole:∀ᶠ u in 𝓝 (0:(ℝ×ℝ)×ℝ),C u∈K→∃h:(ℝ×ℝ)→ℝ,h u.1=u.2 ∧ ContDiffAt ℝ ∞ h u.1 ∧
      ∀ᶠ v in 𝓝 u,C v∈K↔v.2=h v.1:=by
    filter_upwards [ct.eventually paid,it.eventually A.smooth_to,it.eventually A.native_face] with u haveR smooth face
    intro hit
    obtain ⟨ρ,sc,zero,germ,ker⟩:=haveR hit
    have reg:ContMDiffAt 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel ∞ C u:=smooth.comp u (ism u)
    have jet:=the_time_column_of_a_genuine_joint_spacetime_immersion_is_the_same_physical_velocity_of_its_actual_fixed_label_curve C u.1 u.2 (reg.mdifferentiableAt (by simp))
    have line:=face.2.2 rfl
    apply H.a_true_ambient_finite_section_with_its_spacelike_differential_kernel_cuts_the_actual_nonzero_null_coordinate_curves_in_one_smooth_native_clock_graph C u.1 u.2 reg K ρ sc zero germ ker
    change mfderiv 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel C u (0,1)≠0 ∧ H.g (C u) (mfderiv 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel C u (0,1)) (mfderiv 𝓘(ℝ,(ℝ×ℝ)×ℝ) STModel C u (0,1))=0
    rw [←jet];exact ⟨line.2.1,line.2.2⟩
  have p0:C 0∈K:=c0.symm ▸ kp
  obtain ⟨h,h0,s0,graph⟩:=whole.self_of_nhds p0
  let η:=fun y:ℝ×ℝ=>(y,h y)
  let Z:=fun y:ℝ×ℝ=>(show OriginalGeneratorTubeParameters from (h y,(y,0)))
  let Q:=A.toPhysical ∘ Z
  have hzero:h 0=0:=h0
  have j0:η 0=0:=by change ((0:ℝ×ℝ),h 0)=0;rw [hzero];rfl
  have z0:Z 0=0:=by change (h 0,((0:ℝ×ℝ),(0:ℝ)))=0;rw [hzero];rfl
  have q0:Q 0=p:=by change A.toPhysical (Z 0)=p;rw [z0,A.to_zero]
  have full:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ h y:=by
    apply the_same_uninterrupted_height_of_a_genuine_local_section_is_smooth_on_a_fixed_open_angular_germ_when_every_one_of_its_actual_points_has_its_own_smooth_transverse_read S₀ 0 h (s0.of_le (by simp))
    · rw [hzero];exact graph
    · rw [hzero]
      filter_upwards [whole] with y hy
      intro s;obtain ⟨H₀,_,sH,eH⟩:=hy s
      exact ⟨H₀,sH,eH⟩
  have tZ:Tendsto Z (𝓝 0) (𝓝 0):=z0 ▸ (s0.continuousAt.prodMk (continuousAt_id.prodMk continuousAt_const)).tendsto
  have tη:Tendsto η (𝓝 0) (𝓝 0):=j0 ▸ (continuousAt_id.prodMk s0.continuousAt).tendsto
  refine ⟨A,h,hzero,q0,?_,?_⟩
  · filter_upwards [full,tZ.eventually A.smooth_to,tZ.eventually A.native_face,tη.eventually graph] with y hy nat face real
    have zc:ContDiffAt ℝ ∞ Z y:=hy.prodMk (contDiffAt_id.prodMk contDiffAt_const)
    have sm:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ Q y:=nat.comp y (contMDiffAt_iff_contDiffAt.mpr zc)
    exact ⟨hy,sm,real.mpr rfl,face.2.1.mpr rfl,face.1⟩
  · let U:=fun v:M=>((A.read v).2.1,(A.read v).1)
    have rd:Tendsto A.read (𝓝 p) (𝓝 0):=A.read_center ▸ A.read_regular.continuousAt.tendsto
    have u0:U p=0:=by change ((A.read p).2.1,(A.read p).1)=0;rw [A.read_center];rfl
    have tu:Tendsto U (𝓝 p) (𝓝 0):=u0 ▸ (A.read_regular.continuousAt.snd.fst.prodMk A.read_regular.continuousAt.fst).tendsto
    filter_upwards [rd.eventually A.native_face,A.event_inverse,tu.eventually graph] with v fr back eG
    intro cut null
    have f:(A.read v).2.2=0:=fr.2.1.mp (back.symm ▸ null)
    have pEq:A.read v=((A.read v).1,((A.read v).2.1,(0:ℝ))):=Prod.ext rfl (Prod.ext rfl f)
    have cc:C (U v)=v:=(congrArg A.toPhysical pEq).symm.trans back
    have time:(A.read v).1=h (A.read v).2.1:=eG.mp (show C (U v) ∈K by rw [cc];exact cut)
    have re:A.read v=(h (A.read v).2.1,((A.read v).2.1,(0:ℝ))):=Prod.ext time (Prod.ext rfl f)
    exact (congrArg A.toPhysical re).symm.trans back
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_ordinary_point_of_an_actual_spacelike_finite_section_has_one_smooth_clock_over_the_same_two_physical_generator_labels_and_reconstructs_all_points_of_its_actual_closed_horizon_face
