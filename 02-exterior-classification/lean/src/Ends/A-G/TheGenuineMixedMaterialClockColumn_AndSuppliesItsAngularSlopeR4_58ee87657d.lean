import C30RSeatEndsTheActualMaterialFourFrameOfTheOriginalSignedTestIsTheLocalPhysicalTubeItselfWithItsFullJacobianAndItsSameEnteredDOCReadingsAtEveryClockR4
import C30RSeatEndsTheContinuousMaterialHeightOfTheOriginalMixedSectionBecomesSmoothAtEveryPositiveRadiusFromItsOwnActualTimelikeLogColumnR2
import C30RSeatEndsTheActualOneSidedHeightOfTheOriginalSectionHasOneUniformDifferentiableCollarAndTheContinuousDerivativeAlongItsOwnStationaryAngularMotionR2
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A spatially stationary argument in written coordinates carries the actual
time derivative of the physical worldline, including its original base point. -/
theorem the_original_positive_clock_column_is_the_velocity_of_its_physical_curve_in_any_actual_time_preserving_room
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (F:E×ℝ→M)(x:E)(t:ℝ)(c:ℝ→M)(fs:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ F (x,t))
 (eq:(fun u:ℝ=>F (x,u))=ᶠ[𝓝 t] c):
 F (x,t)=c t ∧ mfderiv 𝓘(ℝ,E×ℝ) STModel F (x,t) (0,1)=velocity c t:=by
 let line:=fun u:ℝ=>(x,u)
 have d:HasDerivAt line ((0:E),1) t:=(hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
 have dm:MDifferentiableAt RModel 𝓘(ℝ,E×ℝ) line t:=mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt
 have dl:(mfderiv RModel 𝓘(ℝ,E×ℝ) line t (1:ℝ):E×ℝ)=((0:E),1):=by
   rw [mfderiv_eq_fderiv,d.hasFDerivAt.fderiv];change (1:ℝ) • ((0:E),1)=_;exact one_smul ℝ _
 obtain chain:=mfderiv_comp_apply (I:=RModel) (I':=𝓘(ℝ,E×ℝ)) (I'':=STModel) (g:=F) (f:=line) t (fs.mdifferentiableAt (by simp)) dm (1:ℝ)
 let K:(E×ℝ)→L[ℝ]SpaceTimeModel:=mfderiv 𝓘(ℝ,E×ℝ) STModel F (x,t)
 have dlc:K (0,1)=velocity (F∘line) t:=(congrArg K dl).symm.trans chain.symm
 have agree:F∘line=ᶠ[𝓝 t] c:=eq
 exact ⟨eq.self_of_nhds,dlc.trans (DFunLike.congr_fun (agree.mfderiv_eq (I:=RModel) (I':=STModel)) 1)⟩

private theorem samePhysicalDerivativeAtEqualArguments {L:Type*}[NormedAddCommGroup L][NormedSpace ℝ L]
 (j:L→M){x y:L}(eq:x=y) :
 (mfderiv 𝓘(ℝ,L) STModel j x:L→L[ℝ]SpaceTimeModel)=(mfderiv 𝓘(ℝ,L) STModel j y:L→L[ℝ]SpaceTimeModel):=by
 cases eq
 rfl

/-- The arbitrary 4-frame used by the normalized integral agrees with the
same material clock on its time line.  No orientation of the angular recut
is inferred from that fact. -/
theorem the_true_future_time_velocity_of_the_original_material_clock_is_its_positive_signed_column_in_any_entered_four_frame
 {H:ClassificationInput (M:=M) (S:=S)}(j:SpaceTimeModel→M)(w:SpaceTimeModel)(t:ℝ)(c:ℝ→M)
 (js:ContMDiffAt NativeSpaceTimeModel STModel ∞ j w)(cs:ContMDiffAt RModel STModel ∞ c t)
 (line:(fun s:ℝ=>j (w+s • eAxis 0))=ᶠ[𝓝 0] fun s=>c (t+s))
 (causal:FutureCausal H.g H.timeDirection (c t) (velocity c t)):
 FutureCausal H.g H.timeDirection (j w) (mfderiv NativeSpaceTimeModel STModel j w (eAxis 0)):=by
 have origin:j w=c t:=by simpa only [zero_smul,add_zero] using line.self_of_nhds
 let R₁:=fun s:ℝ=>w+s • eAxis 0
 let R₂:=fun s:ℝ=>t+s
 have d₁:HasDerivAt R₁ (eAxis 0) 0:=by
   simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add w
 have d₂:HasDerivAt R₂ 1 0:=(hasDerivAt_id' (0:ℝ)).const_add t
 have p₁:R₁ 0=w:=by simp [R₁]
 have p₂:R₂ 0=t:=by simp [R₂]
 have dl₁:(mfderiv RModel NativeSpaceTimeModel R₁ 0 (1:ℝ):SpaceTimeModel)=eAxis 0:=by
   rw [mfderiv_eq_fderiv,d₁.hasFDerivAt.fderiv];change (1:ℝ) • eAxis 0=_;exact one_smul ℝ _
 have dl₂:(mfderiv RModel RModel R₂ 0 (1:ℝ):ℝ)=(1:ℝ):=by
   rw [mfderiv_eq_fderiv,d₂.hasFDerivAt.fderiv];change (1:ℝ) • (1:ℝ)=_;exact one_smul ℝ _
 have k₁:=mfderiv_comp_apply (I:=RModel) (I':=NativeSpaceTimeModel) (I'':=STModel) (g:=j) (f:=R₁) 0
     (show MDifferentiableAt NativeSpaceTimeModel STModel j (R₁ 0) from p₁.symm ▸ js.mdifferentiableAt (by simp))
     (mdifferentiableAt_iff_differentiableAt.mpr d₁.differentiableAt) (1:ℝ)
 have k₂:=mfderiv_comp_apply (I:=RModel) (I':=RModel) (I'':=STModel) (g:=c) (f:=R₂) 0
     (show MDifferentiableAt RModel STModel c (R₂ 0) from p₂.symm ▸ cs.mdifferentiableAt (by simp))
     (mdifferentiableAt_iff_differentiableAt.mpr d₂.differentiableAt) (1:ℝ)
 let A:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv NativeSpaceTimeModel STModel j w
 let B:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel c t
 have at₁:(mfderiv NativeSpaceTimeModel STModel j (R₁ 0):SpaceTimeModel→L[ℝ]SpaceTimeModel)=A:=samePhysicalDerivativeAtEqualArguments j p₁
 have at₂:(mfderiv RModel STModel c (R₂ 0):ℝ→L[ℝ]SpaceTimeModel)=B:=samePhysicalDerivativeAtEqualArguments c p₂
 have s₁:velocity (j∘R₁) 0=A (eAxis 0):=k₁.trans ((congrArg (fun D:SpaceTimeModel→L[ℝ]SpaceTimeModel=>D (mfderiv RModel NativeSpaceTimeModel R₁ 0 (1:ℝ))) at₁).trans (congrArg A dl₁))
 have s₂:velocity (c∘R₂) 0=B 1:=k₂.trans ((congrArg (fun D:ℝ→L[ℝ]SpaceTimeModel=>D (mfderiv RModel RModel R₂ 0 (1:ℝ))) at₂).trans (congrArg B dl₂))
 have same:j∘R₁=ᶠ[𝓝 0] c∘R₂:=line
 have vel:mfderiv NativeSpaceTimeModel STModel j w (eAxis 0)=velocity c t:=
    s₁.symm.trans ((DFunLike.congr_fun (same.mfderiv_eq (I:=RModel) (I':=STModel)) (1:ℝ)).trans s₂)
 let pred:=fun (p:M)(v:SpaceTimeModel)=>FutureCausal H.g H.timeDirection p v
 exact (congrArg₂ pred origin vel).mpr causal

set_option maxHeartbeats 1400000 in
/-- Both regularity inputs to the signed integral follow on the very same
strictly positive strip. In particular the original graph height does not
have to be bounded as the true zero radius is approached. -/
theorem the_positive_logarithmic_material_clock_of_the_original_spacetime_gives_the_Geometric_section_height_its_native_smoothness_and_angular_velocity_on_its_own_original_end
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {i:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R i)
 [ChartedSpace (ℝ×ℝ) ↥i.val][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥i.val]
 (α:ActualOriginalAngleMetricAtlas ↥i.val)(a:ℝ)(au:a≤D.use)(J:ℝ×(ℝ×↥i.val)→M)
 (fw:∀l,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)
 (bk:∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (hc:ContinuousOn D.h {z|z.1∈Ioo (0:ℝ) a})
 (graph:∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,z.1.val<a→(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2))
 (doc:∀u∈Ioo (0:ℝ) a,∀v:ℝ×↥i.val,J (u,v)∈H.outside)
 (native:∀u∈Ioo (0:ℝ) a,∀t:ℝ,∀y:↥i.val,let L₄:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ));let w:=(u,t,y)
    ∃f:OpenPartialHomeomorph (ℝ×(ℝ×↥i.val)) M,w∈f.source ∧ J=ᶠ[𝓝 w] f ∧
      ContMDiffAt L₄ STModel ∞ J w ∧ ContMDiffAt STModel L₄ ∞ f.symm (J w))
 (sgn:∀u∈Ioo (0:ℝ) a,∀(t:ℝ)(y:↥i.val),let c:=fun s:ℝ=>J (u,s,y);let p:=c t;let n:=velocity c t
   FutureCausal H.g H.timeDirection p n ∨ FutureCausal H.g H.timeDirection p (-n)):
 ∀z:ℝ×↥i.val,z.1∈Ioo (0:ℝ) a→ContMDiffAt (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ D.h z:=by
 classical
 intro z rz
 let U:Set (ℝ×↥i.val):={u|u.1∈Ioo (0:ℝ) a}
 let l:=z.2;let A:=originalEndTrueAngularProductRoom α l;let E:=signedMaterialTrueNamedCoordinates α l
 let x:=A z;let hh:=D.h∘A.symm;let t:=D.h z
 have lz:l∈(α.chart l).source:=α.centered l
 obtain ⟨az,ax,asm,bsm⟩:=the_original_degree_angular_base_chart_is_smooth_both_ways α l (fw l) (bk l) z lz
 have back:A.symm x=z:=A.left_inv az
 have hxt:hh x=t:=congrArg D.h back
 have openU:IsOpen U:=isOpen_Ioo.preimage continuous_fst
 have hc':ContinuousAt D.h z:=hc.continuousAt (openU.mem_nhds rz)
 have bc:Tendsto A.symm (𝓝 x) (𝓝 z):=by
   have b0:Tendsto A.symm (𝓝 x) (𝓝 (A.symm x)):=bsm.continuousAt.tendsto
   simpa only [back] using b0
 have cx:ContinuousAt hh x:=ContinuousAt.comp (x:=x) (show ContinuousAt D.h (A.symm x) from back.symm ▸ hc') bsm.continuousAt
 let p:H.outside:=⟨J (z.1,t,z.2),doc z.1 rz (t,z.2)⟩
 obtain ⟨_,_,_,F,here,agree,Fs,Fi⟩:=
  the_genuine_positive_material_spacetime_writer_has_its_full_smooth_jacobian_in_the_signed_counting_coordinates_and_retains_the_actual_DOC_event_at_every_true_entered_clock
    H α l (fw l) (bk l) J a z t rz lz p doc (native z.1 rz t z.2)
 let old:R.sectionSet:=⟨R.nonempty.choose,R.nonempty.choose_spec⟩
 let G:SpaceModel→R.sectionSet:=fun v=>let y:=A.symm v
    if hy:y∈U then
      let w:↥(Ioo (0:ℝ) D.a)×↥i.val:=(⟨y.1,hy.1,hy.2.trans_le (au.trans D.bound)⟩,y.2)
      ⟨D.g w,(D.present w (hy.2.trans_le au)).1⟩ else old
 have atG(v:SpaceModel)(hy:A.symm v∈U):(G v).val.val=J ((A.symm v).1,hh v,(A.symm v).2):=by
   dsimp only [G];rw [dif_pos hy]
   exact graph (⟨(A.symm v).1,hy.1,hy.2.trans_le (au.trans D.bound)⟩,(A.symm v).2) hy.2
 have toGraph:Tendsto (fun v:SpaceModel=>(v,hh v)) (𝓝 x) (𝓝 (x,t)):=by
   have h0:Tendsto (fun v:SpaceModel=>(v,hh v)) (𝓝 x) (𝓝 (x,hh x)):=continuousAt_id.prodMk cx
   exact (congrArg (fun s:ℝ=>Tendsto (fun v:SpaceModel=>(v,hh v)) (𝓝 x) (𝓝 (x,s))) hxt).mp h0
 have ge:∀ᶠ v in 𝓝 x,F (v,hh v)=(G v).val.val:=by
   filter_upwards [toGraph.eventually agree,bc.eventually (openU.eventually_mem rz)] with v eq hy
   exact eq.symm.trans (atG v hy).symm
 have tc:Tendsto (fun s:ℝ=>(x,s)) (𝓝 t) (𝓝 (x,t)):=continuousAt_const.prodMk continuousAt_id
 have ce:(fun s:ℝ=>F (x,s))=ᶠ[𝓝 t] (fun s=>J (z.1,s,z.2)):=by
   filter_upwards [tc.eventually agree] with s eq
   change J ((A.symm x).1,s,(A.symm x).2)=F (x,s) at eq
   simpa only [back] using eq.symm
 obtain ⟨orig,vel⟩:=the_original_positive_clock_column_is_the_velocity_of_its_physical_curve_in_any_actual_time_preserving_room F x t (fun s=>J (z.1,s,z.2)) Fs ce
 have sign:let p:=F (x,t);let n:=mfderiv 𝓘(ℝ,SpaceModel×ℝ) STModel F (x,t) (0,1)
    FutureCausal H.g H.timeDirection p n ∨ FutureCausal H.g H.timeDirection p (-n):=by
   let pred:=fun (p:M)(v:SpaceTimeModel)=>FutureCausal H.g H.timeDirection p v ∨ FutureCausal H.g H.timeDirection p (-v)
   exact (congrArg₂ pred orig vel).mpr (sgn z.1 rz t z.2)
 have atx:ContDiffAt ℝ ∞ hh x:=(the_continuous_marked_recrossing_height_of_the_genuine_original_section_in_its_true_positive_normal_tube_is_smooth_from_the_physical_time_column_without_any_axis_bound R x hh G F cx
    (hxt.symm ▸ here) (hxt.symm ▸ Fs) (hxt.symm ▸ Fi) ge (hxt.symm ▸ sign)).1
 have written:ContMDiffAt NativeSpaceModel RModel ∞ hh x:=contMDiffAt_iff_contDiffAt.mpr atx
 apply (written.comp z asm).congr_of_eventuallyEq
 filter_upwards [A.open_source.eventually_mem az] with u hu
 exact (congrArg D.h (A.left_inv hu)).symm

/-- Differentiating in the actual angular motion on the positive strip needs
no extension of the old logarithmic height to zero. -/
theorem the_true_angular_derivative_of_a_regular_positive_material_strip_is_continuous_without_a_zero_radius_height_extension
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (h:ℝ×C→ℝ)(P:ℝ→C→C)(idP:∀y,P 0 y=y)(a:ℝ)
 (motion:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×C=>P z.1 z.2))
 (reg:∀z:ℝ×C,z.1∈Ioo (0:ℝ) a→ContMDiffAt (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel 1 h z):
 let U:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) a};let v:=fun z:ℝ×C=>deriv (fun s:ℝ=>h (z.1,P s z.2)) 0
 ContinuousOn h U ∧ ContinuousOn v U ∧ ∀z∈U,HasDerivAt (fun s=>h (z.1,P s z.2)) (v z) 0:=by
  intro slab v
  let I₁:=RModel;let I₂:=𝓘(ℝ,ℝ×ℝ);let A:=ModelWithCorners.prod I₁ I₂
  have hs(z:ℝ×C)(hz:z∈slab):ContMDiffAt A I₁ 1 h z:=reg z hz
  let f:=fun (z:ℝ×C)(t:ℝ)=>h (z.1,P t z.2)
  have hf(z:ℝ×C)(hz:z∈slab):ContMDiffAt (A.prod I₁) I₁ 1 (Function.uncurry f) (z,0):=by
    let m:=fun w:(ℝ×C)×ℝ=>(w.1.1,P w.2 w.1.2)
    have θ:ContMDiffAt (A.prod I₁) (ModelWithCorners.prod I₁ I₂) 1 (fun w:(ℝ×C)×ℝ=>(w.2,w.1.2)) (z,0):=
      contMDiffAt_snd.prodMk (contMDiffAt_snd.comp (z,(0:ℝ)) contMDiffAt_fst)
    have mt:ContMDiffAt (A.prod I₁) A 1 m (z,0):=
      (contMDiffAt_fst.comp (z,(0:ℝ)) contMDiffAt_fst).prodMk
       (((motion.contMDiffAt (x:=((0:ℝ),z.2))).of_le (m:=1) (by simp)).comp (z,(0:ℝ)) θ)
    have at0:m (z,0)=z:=Prod.ext rfl (idP _)
    have sh:ContMDiffAt A I₁ 1 h (m (z,0)):=at0.symm ▸ hs z hz
    exact sh.comp (z,(0:ℝ)) mt
  have vc'(z:ℝ×C)(hz:z∈slab):ContinuousAt v z:=by
    have hg:ContMDiffAt A I₁ 0 (fun _:ℝ×C=>(0:ℝ)) z:=contMDiffAt_const
    have hi:ContMDiffAt A A 0 (id:ℝ×C→ℝ×C) z:=contMDiffAt_id
    have ho:ContMDiffAt A I₁ 0 (fun _:ℝ×C=>(1:ℝ)) z:=contMDiffAt_const
    have sm:=ContMDiffAt.mfderiv_apply (x₀:=z) f (fun _=>(0:ℝ)) id (fun _=>(1:ℝ))
      (hf z hz) hg hi ho (by simp)
    simpa only [I₁,RModel,inTangentCoordinates_model_space,id_eq,mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv,v,f] using sm.continuousAt
  refine ⟨fun z hz=>(hs z hz).continuousAt.continuousWithinAt,
    fun z hz=>(vc' z hz).continuousWithinAt,?_⟩
  intro z hz
  have line:ContMDiffAt I₁ (A.prod I₁) 1 (fun t:ℝ=>(z,t)) 0:=contMDiffAt_const.prodMk contMDiffAt_id
  have atz:ContMDiffAt I₁ I₁ 1 (f z) 0:=(hf z hz).comp 0 line
  exact ((contMDiffAt_iff_contDiffAt.mp atz).differentiableAt (by decide)).hasDerivAt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_logarithmic_material_clock_of_the_original_spacetime_gives_the_Geometric_section_height_its_native_smoothness_and_angular_velocity_on_its_own_original_end
#print axioms EMClassification.C30RSeatEnds.the_true_future_time_velocity_of_the_original_material_clock_is_its_positive_signed_column_in_any_entered_four_frame
#print axioms EMClassification.C30RSeatEnds.the_true_angular_derivative_of_a_regular_positive_material_strip_is_continuous_without_a_zero_radius_height_extension
