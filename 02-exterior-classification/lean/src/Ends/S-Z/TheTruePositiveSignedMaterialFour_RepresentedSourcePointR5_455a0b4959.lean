import C30RSeatEndsTheActualMaterialFourFrameOfTheOriginalSignedTestIsTheLocalPhysicalTubeItselfWithItsFullJacobianAndItsSameEnteredDOCReadingsAtEveryClockR4
import C30RSeatEndsFreezingTheActualOldHeightUsesTheOriginalProjectionAtItsOwnClockEvenWhenTheMovedAngleLeavesTheSourceChart
import C30RSeatEndsTheGenuineOldFiniteConormalMeasuresTheSamePhysicalClockColumnInEveryAngularWritingOfItsCountedOrdinaryReference
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

set_option maxHeartbeats 1800000 in
/-- Use the actual entered tube before the potentially critical angular re-cut.
The two physical zero-time and old-section readers are evaluated in their own
angle charts. Every presented source point gets the precompact tile which is
actually required by the one original Stokes integral. -/
theorem a_real_stationary_material_tube_with_its_actual_old_section_height_and_physical_clock_sign_pays_every_local_four_frame_of_the_same_registered_normalized_R20_test
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {i:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R i)
 [ChartedSpace (ℝ×ℝ) ↥i.val][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥i.val]
 (r:↥(Ioo (0:ℝ) D.a))(small:r.val<D.use)(q:OrbitSpace H.flow H.outside)
 (B₀ A:ActualSpatialMetricAtlas R.sectionSet)(O:Set R.sectionSet)(oo:IsOpen O)
 (atlases:realSignedStokesAtlasesReadTheirOwnSpacetimeSection R B₀ A)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)(K:Set SpaceModel)
 (α:ActualOriginalAngleMetricAtlas ↥i.val)(b:ℝ×↥i.val→OrbitSpace H.flow H.outside)
 (T:∀j:↥{z:ℝ×↥i.val|z.1∈Ioo 0 r.val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 r.val)
 (G:ℝ×↥i.val→R.sectionSet)(h v:ℝ×↥i.val→ℝ)(J:ℝ×(ℝ×↥i.val)→M)(ξ:ℝ)
 (unit:ξ*ξ=1)
 (fw:∀l,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (α.chart l) (α.chart l).source)
 (bk:∀l,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (α.chart l).symm (α.chart l).target)
 (written:∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,b (z.1.val,z.2)=D.b z)
 (reg:∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,z.1.val<r.val→
      (G (z.1.val,z.2)).val=D.g z ∧ h (z.1.val,z.2)=D.h (z.1.val,z.2))
 (zero:∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→∃p:H.actualOutsideOpen,p.val=J (z.1,0,z.2) ∧ b z=H.actualOrbitProjection p)
 (graph:∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→(G z).val.val=J (z.1,h z,z.2))
 (doc:∀t∈Ioo (0:ℝ) r.val,∀w:ℝ×↥i.val,J (t,w)∈H.outside)
 (act:∀t∈Ioo (0:ℝ) r.val,∀s (w:ℝ×↥i.val),J (t,w.1+s,D.P.eval s w.2)=H.flow.eval (ξ*s) (J (t,w)))
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×↥i.val=>D.P.eval w.1 w.2))
 (hd:∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→ContMDiffAt (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel 1 h z)
 (slope:∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→HasDerivAt (fun s:ℝ=>h (z.1,D.P.eval s z.2)) (v z) 0)
 (native:∀u∈Ioo (0:ℝ) r.val,∀t:ℝ,∀y:↥i.val,let L₄:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ));let w:=(u,t,y)
    ∃f:OpenPartialHomeomorph (ℝ×(ℝ×↥i.val)) M,w∈f.source ∧ J=ᶠ[𝓝 w] f ∧
      ContMDiffAt L₄ STModel ∞ J w ∧ ContMDiffAt STModel L₄ ∞ f.symm (J w))
 (orient:∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→∀(j:SpaceTimeModel→M)(w:SpaceTimeModel),
   ContMDiffAt NativeSpaceTimeModel STModel ∞ j w→
   ((fun s:ℝ=>j (w+s • eAxis 0))=ᶠ[𝓝 0] fun s=>J (z.1,h z+s,z.2))→
   let p:=J (z.1,h z,z.2)
   (∃(d:M→ℝ)(L:Set M),IsOpen L ∧ p∈L ∧
     (∀a:H.outside,a.val∈L→(a∈R.sectionSet↔d a.val=0)) ∧ MDifferentiableAt STModel RModel d p ∧
     (0:ℝ)<(mfderiv STModel RModel d p (H.timeDirection p):ℝ) ∧ 0<ξ*fderiv ℝ (d∘j) w (eAxis 0)) ∨
     FutureCausal H.g H.timeDirection (j w) (ξ • mfderiv NativeSpaceTimeModel STModel j w (eAxis 0)))
 (capture:∀x:↥(Ioo (0:ℝ) D.a)×↥i.val,x.1.val<r.val→D.b x∈e.symm '' K→
      ∃j,(x.1.val,x.2)∈(T j).T.source):
 originalSingleGeometricReadAtRepresentedMaterialPoints R D r q B₀ A O e K α b T G h v:=by
 classical
 intro z rz gz member
 let C:=↥i.val;let L:=RModel.prod 𝓘(ℝ,ℝ×ℝ)
 let π:=fun p:R.sectionSet=>H.actualOrbitProjection p.val
 let ι:=fun p:R.sectionSet=>p.val.val
 let warp:=fun z:ℝ×C=>(z.1,D.P.eval (-h z) z.2)
 have πeq(u:ℝ×C)(hu:u.1∈Ioo 0 r.val):π (G u)=b (warp u):=by
   let o:↥(Ioo (0:ℝ) D.a)×C:=(⟨u.1,hu.1,hu.2.trans r.property.2⟩,u.2)
   have eq:=reg o hu.2
   calc π (G u)=H.actualOrbitProjection (D.g o):=congrArg H.actualOrbitProjection eq.1
        _=D.b (o.1,D.P.eval (-(h u)) u.2):=by rw [eq.2];exact (D.present o (hu.2.trans small)).2
        _=b (warp u):=(written _).symm
 let w₀:↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,rz.1,rz.2.trans r.property.2⟩,D.P.eval (-h z) z.2)
 have b₀:D.b w₀∈e.symm '' K:=by rw [←written w₀];exact (πeq z rz) ▸ member
 obtain ⟨j,entered⟩:=capture w₀ rz.2 b₀
 let l:=z.2;let a:=originalEndTrueAngularProductRoom α l;let E:=signedMaterialTrueNamedCoordinates α l
 let point:=fun y:SpaceModel=>a.symm y
 let χ:=fun y:SpaceModel=>G (point y)
 let hw:=fun y:SpaceModel=>h (point y)
 let x₀:=a z
 let p:=G z
 let lift:=genuineSignedMaterialDocWriter H J α l p.val
 let raw:=fun u:SpaceTimeModel=>(lift u).val
 let Q:=physicalDegreeRadiusAngleLinear
 have coord:=the_original_degree_angular_base_chart_is_smooth_both_ways α l (fw l) (bk l)
 have rcont:Continuous (fun u:SpaceModel=>(Q u).1):=continuous_fst.comp Q.continuous
 have idx(rx:ℝ×C)(an:rx.2∈(α.chart l).source):
   Q (a rx)=(rx.1,α.chart l rx.2):=Q.apply_symm_apply _
 have az:z∈a.source:=(coord z (α.centered l)).1
 have xa:x₀∈a.target:=a.map_source az
 have zx:point x₀=z:=a.left_inv az
 have g₀:χ x₀=G z:=congrArg G zx
 have geom(x:SpaceModel)(ax:x∈a.target)(rx:(Q x).1∈Ioo 0 r.val):
    ContDiffAt ℝ ∞ hw x ∧
    ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x ∧
    ∃c:OpenPartialHomeomorph R.sectionSet SpaceModel,χ x∈c.source ∧ x∈c.target ∧
       c (χ x)=x ∧ (c.symm:SpaceModel→R.sectionSet)=χ:=by
   let u:=point x
   have au:a u=x:=a.right_inv ax
   have an:u.2∈(α.chart l).source:=(a.map_target ax).1.2
   have rx':u.1∈Ioo 0 r.val:=rx
   have back:ContMDiffAt NativeSpaceModel L ∞ point x:=au ▸ (coord u an).2.2.2
   have hs:DifferentiableAt ℝ hw x:=mdifferentiableAt_iff_differentiableAt.mp
        (((hd u rx').mdifferentiableAt (by simp)).comp x (back.mdifferentiableAt (by simp)))
   obtain ⟨_,_,_,F,atF,agree,fs,fb⟩:=
    the_genuine_positive_material_spacetime_writer_has_its_full_smooth_jacobian_in_the_signed_counting_coordinates_and_retains_the_actual_DOC_event_at_every_true_entered_clock
      H α l (fw l) (bk l) J r.val u (h u) rx' an p.val doc (native u.1 rx' (h u) u.2)
   have pair:(a u,h u)=(x,hw x):=Prod.ext au rfl
   have hf:(x,hw x)∈F.source:=pair ▸ atF
   have fws:ContMDiffAt 𝓘(ℝ,SpaceModel×ℝ) STModel ∞ F (x,hw x):=pair ▸ fs
   have bws:ContMDiffAt STModel 𝓘(ℝ,SpaceModel×ℝ) ∞ F.symm (F (x,hw x)):=pair ▸ fb
   have same:(J∘E.symm)=ᶠ[𝓝 (x,hw x)] F:=pair ▸ agree
   have cont:ContinuousAt (fun y:SpaceModel=>(y,hw y)) x:=continuousAt_id.prodMk hs.continuousAt
   have sg:∀ᶠ y in 𝓝 x,F (y,hw y)=(χ y).val.val:=by
     filter_upwards [cont.tendsto.eventually same,(isOpen_Ioo.preimage rcont).eventually_mem rx] with y hy hr
     exact hy.symm.trans (graph (point y) hr).symm
   obtain ⟨hsm,c,chx,xt,cx,_,right⟩:=
    the_genuine_regular_positive_material_graph_produces_its_actual_old_section_coordinate_with_the_given_material_writer_as_its_literal_inverse R x hw χ F hs hf fws bws sg
   have comb:ContMDiffAt NativeSpaceModel 𝓘(ℝ,SpaceModel×ℝ) ∞ (fun y:SpaceModel=>(y,hw y)) x:=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk hsm)
   have source:ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x:=
      (fws.comp x comb).congr_of_eventuallyEq (sg.mono (fun y hy=>hy.symm))
   exact ⟨hsm,source,c,chx,xt,cx,right⟩
 have xr:(Q x₀).1∈Ioo 0 r.val:=by rw [idx z (α.centered l)];exact rz
 obtain ⟨h₀,w₀',c,cs,ct,cx,cinv⟩:=geom x₀ xa xr
 have cχ:ContinuousAt χ x₀:=cinv ▸ c.symm.continuousAt ct
 have wcont:ContinuousAt (fun x:SpaceModel=>warp (point x)) x₀:=by
   have base:ContinuousAt point x₀:=a.symm.continuousAt xa
   have angle:=ps.continuous.continuousAt.comp (h₀.continuousAt.neg.prodMk (continuous_snd.continuousAt.comp base))
   exact (continuous_fst.continuousAt.comp base).prodMk angle
 have inO:χ x₀∈O:=g₀.symm ▸ gz
 have inA:χ x₀∈(A.chart p).source:=g₀.symm ▸ A.memSource p
 have inT:warp (point x₀)∈(T j).T.source:=by rw [zx];exact entered
 have good:∀ᶠ x:SpaceModel in 𝓝 x₀,x∈c.target ∧ x∈a.target ∧ (Q x).1∈Ioo 0 r.val ∧
      χ x∈O ∧ χ x∈(A.chart p).source ∧ warp (point x)∈(T j).T.source:=by
   filter_upwards [c.open_target.eventually_mem ct,a.open_target.eventually_mem xa,
     (isOpen_Ioo.preimage rcont).eventually_mem xr,cχ.tendsto.eventually (oo.eventually_mem inO),
     cχ.tendsto.eventually ((A.chart p).open_source.eventually_mem inA),
     wcont.tendsto.eventually ((T j).T.open_source.eventually_mem inT)] with x c₁ c₂ h₁ h₂ h₃ h₄
   exact ⟨c₁,c₂,h₁,h₂,h₃,h₄⟩
 obtain ⟨δ,δp,hδ⟩:=Metric.mem_nhds_iff.mp good
 let U:=Metric.ball x₀ (δ/2);let K₀:=Metric.closedBall x₀ (δ/2)
 have inn:U⊆K₀:=Metric.ball_subset_closedBall
 have kg:K₀⊆Metric.ball x₀ δ:=Metric.closedBall_subset_ball (half_lt_self δp)
 have data(x:SpaceModel)(hx:x∈U):x∈c.target ∧ x∈a.target ∧ (Q x).1∈Ioo 0 r.val ∧ χ x∈O ∧ χ x∈(A.chart p).source ∧ warp (point x)∈(T j).T.source:=hδ (kg (inn hx))
 refine ⟨p,c,U,K₀,j,l,?_,Metric.isOpen_ball,(fun x h=>(data x h).1),?_,inn,
    isCompact_closedBall _ _,(fun x h=>(hδ (kg h)).2.1),(fun x h=>(hδ (kg h)).2.2.1),?_⟩
 · change G z∈c.source ∧ c (G z)∈U
   rw [←g₀,cx];exact ⟨cs,Metric.mem_ball_self (half_pos δp)⟩
 · intro y hy
   have sy:χ (c y)=y:=by rw [←cinv];exact c.left_inv hy.1
   exact sy ▸ (data _ hy.2).2.2.2.1
 · unfold OriginalR20GeometricMaterialTile
   intro ι' π' Q' ei ej point' warp' hw' F
   have ret(x:SpaceModel)(hx:x∈U):c.symm x=χ x:=congrFun cinv x
   have qg(x:SpaceModel)(hx:x∈U):π' (c.symm x)=b (warp (point x)):=by
     rw [ret x hx];exact πeq _ (data x hx).2.2.1
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · intro x hx;rw [ret x hx];exact (data x hx).2.2.2.2.1
   · intro x hx;rw [Function.comp_apply,qg x hx];exact ((T j).native _ (data x hx).2.2.2.2.2).1
   · intro x hx
     have ax: x∈a.target:=(data x hx).2.1
     exact ⟨ax.2.2,((T j).domain _ (data x hx).2.2.2.2.2).1,(data x hx).2.2.2.2.2⟩
   · intro x hx;exact ⟨(ret x hx).symm,(congrArg e (qg x hx)).trans (((T j).native _ (data x hx).2.2.2.2.2).2.symm)⟩
   · intro x hx
     obtain ⟨hs,ambient,_⟩:=geom x (data x hx).2.1 (data x hx).2.2.1
     rw [cinv]
     exact ⟨((atlases p χ x (data x hx).2.2.2.2.1 ambient).1).differentiableAt (by simp),hs.differentiableAt (by simp)⟩
   · intro x hx;exact slope _ (data x hx).2.2.1
   · intro x hx
     let u:=point x
     have ax:x∈a.target:=(data x hx).2.1
     have au:a u=x:=a.right_inv ax
     have an:u.2∈(α.chart l).source:=(a.map_target ax).1.2
     have ru:u.1∈Ioo 0 r.val:=(data x hx).2.2.1
     obtain ⟨hs,ambient,_⟩:=geom x ax ru
     have chpt:c.symm x=G u:=ret x hx
     have trueOld:ι' (c.symm x)=J (u.1,h u,u.2):=(congrArg ι' chpt).trans (graph u ru)
     obtain ⟨read,enteredJ,rank,_⟩:=
       the_genuine_positive_material_spacetime_writer_has_its_full_smooth_jacobian_in_the_signed_counting_coordinates_and_retains_the_actual_DOC_event_at_every_true_entered_clock
        H α l (fw l) (bk l) J r.val u (h u) ru an p.val doc (native _ ru (h u) u.2)
     let ζ:=restTimeWrittenSlice (hw x) x
     have clockAt:restTimeWrittenSlice (h u) (a u)=ζ:=congrArg (restTimeWrittenSlice (h u)) au
     have smooth:ContMDiffAt NativeSpaceTimeModel STModel ∞ lift ζ:=clockAt ▸ enteredJ
     have inj:Injective (mfderiv NativeSpaceTimeModel STModel raw ζ):=clockAt ▸ rank
     have slice(w:SpaceModel)(s:ℝ)(rr:(Q w).1∈Ioo 0 r.val):raw (restTimeWrittenSlice s w)=J ((point w).1,s,(point w).2):=read w s rr
     have graphOld:(ι'∘(c.symm:SpaceModel→R.sectionSet))=ᶠ[𝓝 x] fun w=>raw (restTimeWrittenSlice (hw w) w):=by
       filter_upwards [(isOpen_Ioo.preimage rcont).eventually_mem ru] with w hr
       rw [Function.comp_apply,cinv,slice _ _ hr];exact graph _ hr
     have asrc:H.actualOrbitProjection (lift ζ)∈e.source:=by
       have pq:lift ζ=(c.symm x).val:=Subtype.ext ((slice x _ ru).trans trueOld.symm)
       rw [pq];change π' (c.symm x)∈e.source
       rw [qg x hx];exact ((T j).native _ (data x hx).2.2.2.2.2).1
     let traj:=fun s:ℝ=>(u.1,D.P.eval (ξ*s) u.2)
     let U₁:=fun s:ℝ=>a (traj s)
     have zt:traj 0=u:=by simp [traj,D.P.zero]
     have uz:U₁ 0=x:=by change a (traj 0)=x;rw [zt,au]
     have uw:ContMDiffAt RModel L ∞ traj 0:=
       contMDiffAt_const.prodMk (ps.contMDiffAt.comp 0 ((contMDiffAt_const.mul contMDiffAt_id).prodMk contMDiffAt_const))
     have ud:DifferentiableAt ℝ U₁ 0:=mdifferentiableAt_iff_differentiableAt.mp
       (((show ContMDiffAt L NativeSpaceModel ∞ a (traj 0) from zt.symm ▸ (coord u an).2.2.1).comp 0 uw).mdifferentiableAt (by simp))
     have trajEnter:∀ᶠ s in 𝓝 0,traj s∈a.source:=uw.continuousAt.tendsto.eventually (a.open_source.eventually_mem (zt.symm ▸ a.map_target ax))
     have action:((fun s:ℝ=>H.flow.eval s (raw ζ))=ᶠ[𝓝 0]
         fun s=>raw (restTimeWrittenSlice (ξ*s+hw x) (U₁ s))):=by
       filter_upwards [trajEnter] with s he
       have fix:point (U₁ s)=traj s:=a.left_inv he
       have sameR:(Q (U₁ s)).1=u.1:=by
         change (Q (a (traj s))).1=(traj s).1;rw [idx (traj s) he.1.2]
       have μ:ξ*(ξ*s)=s:=by rw [←mul_assoc,unit,one_mul]
       rw [slice _ _ ru,slice _ _ (sameR.symm ▸ ru),fix,add_comm (ξ*s) (hw x)]
       simpa only [μ] using (act u.1 ru (ξ*s) (hw x,u.2)).symm
     have axis:((fun s:ℝ=>raw (ζ+s • eAxis 0))=ᶠ[𝓝 0] fun s=>J (u.1,h u+s,u.2)):=by
       apply Eventually.of_forall;intro s
       have shift:ζ+s • eAxis 0=restTimeWrittenSlice (hw x+s) x:=by
         unfold ζ restTimeWrittenSlice;rw [add_smul];abel
       change raw (ζ+s • eAxis 0)=J (u.1,h u+s,u.2)
       rw [shift];exact slice x _ ru
     have js:ContMDiffAt NativeSpaceTimeModel STModel ∞ raw ζ:=
       (ContMDiffAt.subtypeVal_comp_iff H.actualOutsideOpen lift ζ).mpr smooth
     have measured:=orient u ru raw ζ js axis
     have frozen:∀ᶠ y in 𝓝 x,∃p:H.actualOutsideOpen,
        F (-hw x,y)=e (H.actualOrbitProjection p) ∧ H.flow.eval (ξ*hw x) p.val=raw (restTimeWrittenSlice (hw x) y):=by
       have ac:ContinuousAt point x:=a.symm.continuousAt ax
       have moved:ContinuousAt (fun y:SpaceModel=>((point y).1,D.P.eval (-hw x) (point y).2)) x:=
         (continuous_fst.continuousAt.comp ac).prodMk (ps.continuous.continuousAt.comp (continuousAt_const.prodMk (continuous_snd.continuousAt.comp ac)))
       have mt:((point x).1,D.P.eval (-hw x) (point x).2)∈(T j).T.source:=(data x hx).2.2.2.2.2
       filter_upwards [moved.tendsto.eventually ((T j).T.open_source.eventually_mem mt),
          (isOpen_Ioo.preimage rcont).eventually_mem ru] with y hy ry
       let w:=point y
       let w':=(w.1,D.P.eval (-hw x) w.2)
       obtain ⟨p,hp,hb⟩:=zero w' ry
       refine ⟨p,((T j).native w' hy).2.trans (congrArg e hb),?_⟩
       rw [hp,slice _ _ ry]
       have eq:= (act w.1 ry (hw x) (0,w'.2)).symm
       change H.flow.eval (ξ*hw x) (J (w.1,0,D.P.eval (-hw x) w.2))=J (w.1,hw x,w.2)
       change H.flow.eval (ξ*hw x) (J (w.1,0,D.P.eval (-hw x) w.2))=J (w.1,0+hw x,D.P.eval (hw x) (D.P.eval (-hw x) w.2)) at eq
       simpa only [zero_add,←D.P.add,add_neg_cancel,D.P.zero] using eq
     apply freezing_the_actual_material_height_in_its_own_positive_room_pays_the_entire_R20_four_frame_without_identifying_the_source_and_the_distant_frozen_angle_charts R B₀ e c x (data x hx).1 lift hw ξ U₁ F hs smooth inj
     · rw [cinv];exact ((atlases p χ x (data x hx).2.2.2.2.1 ambient).2).differentiableAt (by simp)
     · exact graphOld
     · exact asrc
     · exact uz
     · exact ud
     · exact action
     · rcases measured with ⟨d,V,vo,pv,lev,ds,time,sgn⟩|causal
       · left
         have same:ι' (c.symm x)=J (u.1,h u,u.2):=trueOld
         refine ⟨d,(show MDifferentiableAt STModel RModel d (ι' (c.symm x)) from same.symm ▸ ds),
           (show (0:ℝ)<(mfderiv STModel RModel d (ι' (c.symm x)) (H.timeDirection (ι' (c.symm x))):ℝ) from same.symm ▸ time),sgn,?_⟩
         have ac:ContinuousAt (ι'∘(c.symm:SpaceModel→R.sectionSet)) x:=by
           rw [cinv];exact ambient.continuousAt
         exact (ac.tendsto.eventually (vo.eventually_mem (show ι' (c.symm x)∈V from same.symm ▸ pv))).mono (fun w hw=>(lev (c.symm w).val hw).mp (c.symm w).property)
       · exact Or.inr causal
     · exact frozen
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_real_stationary_material_tube_with_its_actual_old_section_height_and_physical_clock_sign_pays_every_local_four_frame_of_the_same_registered_normalized_R20_test
