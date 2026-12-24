import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
import C30RSeatEndsTheOriginalDoubleMarkedSpacelikeSectionHasItsActualEventGraphOnTheEntireClosedNonnegativeProductIncludingItsTrueFiniteCentreR4
import C30RSeatEndsTheContinuousClosedPairOfPhysicalNormalReadingsGivesItsOwnPositiveLogRecutInTheSameMovingObserverGaugeWithoutBoundingTheBoundaryClockR4
open Set Filter Function Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- When the selected section label is itself an attained bifurcation
origin, produce its ACTUAL closed physical patch and its open logarithmic
height in the observer axes of the same compact material component.  No
height or independent recut is supplied.  The centre may be approached
through nearby ordinary horizon labels on either face. -/
theorem at_the_true_double_origin_the_original_positive_recut_has_its_both_actual_observer_normal_amplitudes_tending_to_zero_with_its_own_spacetime_event
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(ic:Continuous i)
    (c:C)(mark:(i c).val∈edgeOf R.sectionSet)
    (A:(o:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark o.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(reads:SameOriginalMaterialObserverLegReading H A h (i c))
    (w:C→ℝ)(wc:Continuous w):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun z:X=>z.val.point
    let k:=fun x:X=>(A x).gaugedOutgoing (h x);let n:=fun x:X=>(A x).gaugedIncoming (h x)
    let J:=fun (r l:ℝ)(x:C)=>H.actualExpBase (originalCornerNormalPhase q k n (i x) (r*Real.exp (l+w x)) (r*Real.exp (-(l+w x))))
    ∃ε>0,∃W:Set C,IsOpen W ∧ c∈W ∧ ∃(T:ℝ×C→ℝ)(G:ℝ×C→M),
      ContinuousOn T (Ioo 0 ε ×ˢ W) ∧ ContinuousOn G (Ico 0 ε ×ˢ W) ∧
      (∀z∈Ioo 0 ε ×ˢ W,J z.1 (T z) z.2∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ G z=J z.1 (T z) z.2) ∧ G (0,c)=q (i c) ∧
      Tendsto (fun z:ℝ×C=>(z.1*Real.exp (T z+w z.2),z.1*Real.exp (-(T z+w z.2)),z.2))
        (𝓝[Ioi (0:ℝ)×ˢuniv] ((0:ℝ),c)) (𝓝 ((0:ℝ),(0:ℝ),c)):=by
  classical
  intro X q k n J
  let l:edgeOf R.sectionSet:=⟨(i c).val,mark⟩
  let B:=A (i c);let p:=q (i c);let e:=extChartAt STModel p
  let Y:=OriginalCornerTransversePlane B.room.axis
  let Q:=B.room.actualAngularLipImmersion
  let η:=B.room.actualDoubleAngle∘q
  let θ:=η∘i
  let col:=fun (b:Bool)(y:Y)=>fderiv ℝ (e∘(B.foot b).flow) (y,0) ((0,1):Y×ℝ)
  let F:=fun (u v:ℝ)(y:Y)=>H.actualExpBase (Q y,chartBackward p (Q y) (u • col true y+v • col false y))
  obtain ⟨α,β,as_,bs,ap,bp,at0,atc,pair⟩:=reads
  have θ0:θ c=0:=at0
  have θc:Tendsto θ (𝓝 c) (𝓝 0):=θ0 ▸ (atc.comp ic.continuousAt).tendsto
  have qCont:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  obtain ⟨_,_,_,sm⟩:=B.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum B.side B.sideRead
  have θreg:∀ᶠ x in 𝓝 c,ContinuousAt θ x:=by
    filter_upwards [((qCont.comp ic).tendsto c).eventually sm] with x hx
    exact hx.1.continuousAt.comp (qCont.comp ic).continuousAt
  obtain ⟨a,pa,δ,dp,V,vo,zv,b,u,v,cu,cv,field,data,centre⟩:=
    the_true_double_label_of_the_original_degree_one_section_produces_one_continuous_actual_cut_event_on_the_closed_quadrant_including_the_axis_where_its_physical_boundary_changes_face R l B
  let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
  let Z:=↥(Ico (0:ℝ) δ)×↥V
  have genuine(z:Z):u z*v z=z.1.val ∧ (0<z.1.val→0<u z ∧ 0<v z ∧ F (u z) (v z) z.2.val∈S₁):=by
    obtain ⟨_,_,_,prod,openArc,_,_⟩:=data z
    refine ⟨prod,?_⟩
    intro pos
    obtain ⟨up,vp,hs,zc⟩:=openArc pos
    exact ⟨up,vp,⟨⟨_,B.inside hs⟩,zc,rfl⟩⟩
  have central(z:Z)(small:z.1.val=0)(same:z.2.val=θ c):F (u z) (v z) z.2.val=p:=
    (centre z small (same.trans θ0)).2.2
  have αcont:∀ᶠ y:Y in 𝓝 0,ContinuousAt α y:=
    ((as_.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)).mono (fun _ h=>h.continuousAt)
  have βcont:∀ᶠ y:Y in 𝓝 0,ContinuousAt β y:=
    ((bs.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)).mono (fun _ h=>h.continuousAt)
  -- Apply the original physical patch theorem to the joint observation
  -- (event, two axis components), so the same witness retains both coordinates.
  let F':=fun (u₀ v₀:ℝ)(y:Y)=>(F u₀ v₀ y,u₀,v₀)
  let J':=fun (r t:ℝ)(y:C)=>(J r t y,(r*Real.exp (t+w y))*α (θ y),(r*Real.exp (-(t+w y)))*β (θ y))
  have field':Continuous (fun z:Z=>F' (u z) (v z) z.2.val):=field.prodMk (cu.prodMk cv)
  have data':∀z:Z,u z*v z=z.1.val ∧
      (0<z.1.val→0<u z ∧ 0<v z ∧ F' (u z) (v z) z.2.val∈S₁×ˢ(univ:Set (ℝ×ℝ))):=by
    intro z
    refine ⟨(genuine z).1,?_⟩
    intro hz
    obtain ⟨pu,pv,hit⟩:=(genuine z).2 hz
    exact ⟨pu,pv,hit,mem_univ _⟩
  have centre':∀z:Z,z.1.val=0→z.2.val=θ c→F' (u z) (v z) z.2.val=(p,(0:ℝ),(0:ℝ)):=by
    intro z zero same
    have pay:=centre z zero (same.trans θ0)
    exact Prod.ext (central z zero same) (Prod.ext pay.1 pay.2.1)
  have near:∀ᶠ y in 𝓝 c,ContinuousAt θ y ∧ ContinuousAt (α∘θ) y ∧ ContinuousAt (β∘θ) y ∧ ContinuousAt w y ∧ 0<α (θ y) ∧ 0<β (θ y) ∧
      ∀r t:ℝ,J' r t y=F' ((r*Real.exp (t+w y))*α (θ y)) ((r*Real.exp (-(t+w y)))*β (θ y)) (θ y):=by
    filter_upwards [θreg,θc.eventually αcont,θc.eventually βcont,θc.eventually (as_.continuousAt.eventually (Ioi_mem_nhds ap)),θc.eventually (bs.continuousAt.eventually (Ioi_mem_nhds bp)),(ic.tendsto c).eventually pair] with x tx ax bx pos neg real
    refine ⟨tx,ax.comp tx,bx.comp tx,wc.continuousAt,pos,neg,?_⟩
    intro r l
    let u₀:=r*Real.exp (l+w x);let v₀:=r*Real.exp (-(l+w x))
    refine Prod.ext ?_ (by rfl)
    change H.actualExpBase (originalCornerNormalPhase q k n (i x) u₀ v₀)=F (u₀*α (θ x)) (v₀*β (θ x)) (θ x)
    unfold F
    apply congrArg (fun V : M × SpaceTimeModel => H.actualExpBase V)
    rw [mul_smul u₀ (α (θ x)) (col true (θ x)),mul_smul v₀ (β (θ x)) (col false (θ x))]
    exact real u₀ v₀
  obtain ⟨ε,ep,W,wo,icW,T,P,tc,pc,cut,pt⟩:=
    joint_physical_normal_readings_on_a_closed_corner_rectangle_transfer_to_the_same_balanced_observer_radius_and_give_a_continuous_clock_only_on_the_positive_half c (p,(0:ℝ),(0:ℝ)) (S₁×ˢ(univ:Set (ℝ×ℝ))) θ (α∘θ) (β∘θ) w F' J' δ dp V vo (θ0.symm ▸ zv) u v cu cv field' data' centre' near
  let z₀:ℝ×C:=(0,c)
  let D:=Ioi (0:ℝ)×ˢ(univ:Set C)
  let U:=Ioo (0:ℝ) ε×ˢW
  let Zc:=Ico (0:ℝ) ε×ˢW
  let L:=𝓝[D] z₀
  have base:z₀∈Zc:=⟨⟨le_rfl,ep⟩,icW⟩
  have iid:Tendsto (id:ℝ×C→ℝ×C) L (𝓝 z₀):=tendsto_id.mono_left nhdsWithin_le_nhds
  have yc:Tendsto (fun z:ℝ×C=>z.2) L (𝓝 c):=continuous_snd.continuousAt.tendsto.comp iid
  have rc:Tendsto (fun z:ℝ×C=>z.1) L (𝓝 (0:ℝ)):=continuous_fst.continuousAt.tendsto.comp iid
  have rin:∀ᶠ z in L,z∈U:=by
    filter_upwards [show D∈L from self_mem_nhdsWithin,rc.eventually (Iio_mem_nhds ep),yc.eventually (wo.mem_nhds icW)] with z zd b v
    exact ⟨⟨zd.1,b⟩,v⟩
  have cin:Tendsto (id:ℝ×C→ℝ×C) L (𝓝[Zc] z₀):=tendsto_nhdsWithin_iff.mpr
    ⟨iid,rin.mono (fun z hz=>(show z∈Zc from ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩))⟩
  have pl:Tendsto P L (𝓝 (p,(0:ℝ),(0:ℝ))):=pt ▸ (pc z₀ base).tendsto.comp cin
  have al:Tendsto (fun z:ℝ×C=>(P z).2.1) L (𝓝 (0:ℝ)):=(continuous_fst.comp continuous_snd).continuousAt.tendsto.comp pl
  have bl:Tendsto (fun z:ℝ×C=>(P z).2.2) L (𝓝 (0:ℝ)):=(continuous_snd.comp continuous_snd).continuousAt.tendsto.comp pl
  let U₀:=fun z:ℝ×C=>z.1*Real.exp (T z+w z.2)
  let V₀:=fun z:ℝ×C=>z.1*Real.exp (-(T z+w z.2))
  have unscale (a b scale:ℝ×C→ℝ)(d:ℝ)(dn:d≠0)(ax:Tendsto a L (𝓝 (0:ℝ)))
      (sx:Tendsto scale L (𝓝 d))(together:∀ᶠ z in L,a z=b z*scale z):Tendsto b L (𝓝 0):=by
    have quot:Tendsto (fun z=>a z/scale z) L (𝓝 0):=by
      have eqF:(a/scale)=(fun z=>a z/scale z):=by funext z; rfl
      have real:=ax.div sx dn
      rw [eqF,zero_div] at real
      exact real
    apply quot.congr'
    filter_upwards [together,sx.eventually (isOpen_compl_singleton.mem_nhds dn)] with z h nz
    rw [h,mul_div_cancel_right₀ _ nz]
  have aa:Tendsto U₀ L (𝓝 0):=unscale (fun z=>(P z).2.1) U₀ (fun z=>α (θ z.2)) (α (θ c)) near.self_of_nhds.2.2.2.2.1.ne' al
    (near.self_of_nhds.2.1.tendsto.comp yc)
    (rin.mono (fun z hz=>congrArg (fun w:M×ℝ×ℝ=>w.2.1) (cut z hz).2))
  have bb:Tendsto V₀ L (𝓝 0):=unscale (fun z=>(P z).2.2) V₀ (fun z=>β (θ z.2)) (β (θ c)) near.self_of_nhds.2.2.2.2.2.1.ne' bl
    (near.self_of_nhds.2.2.1.tendsto.comp yc)
    (rin.mono (fun z hz=>congrArg (fun w:M×ℝ×ℝ=>w.2.2) (cut z hz).2))
  refine ⟨ε,ep,W,wo,icW,T,fun z=>(P z).1,tc,continuous_fst.comp_continuousOn pc,?_,congrArg Prod.fst pt,aa.prodMk_nhds (bb.prodMk_nhds yc)⟩
  intro z hz
  have pay:=cut z hz
  exact ⟨pay.1.1,congrArg Prod.fst pay.2⟩

theorem any_material_section_mark_which_is_its_own_bifurcation_origin_supplies_the_actual_original_section_patch_in_the_very_same_normalized_component_frame
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(ic:Continuous i)
    (c:C)(mark:(i c).val∈edgeOf R.sectionSet)
    (A:(o:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark o.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(reads:SameOriginalMaterialObserverLegReading H A h (i c))
    (w:C→ℝ)(wc:Continuous w):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun z:X=>z.val.point
    let k:=fun x:X=>(A x).gaugedOutgoing (h x);let n:=fun x:X=>(A x).gaugedIncoming (h x)
    let J:=fun (r l:ℝ)(x:C)=>H.actualExpBase (originalCornerNormalPhase q k n (i x) (r*Real.exp (l+w x)) (r*Real.exp (-(l+w x))))
    ∃ε>0,∃W:Set C,IsOpen W ∧ c∈W ∧ ∃(T:ℝ×C→ℝ)(G:ℝ×C→M),
      ContinuousOn T (Ioo 0 ε ×ˢ W) ∧ ContinuousOn G (Ico 0 ε ×ˢ W) ∧
      (∀z∈Ioo 0 ε ×ˢ W,J z.1 (T z) z.2∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ G z=J z.1 (T z) z.2) ∧ G (0,c)=q (i c):=by
  intro X q k n J
  obtain ⟨ε,ep,W,wo,cw,T,G,tc,gc,clip,cent,_⟩:=
    at_the_true_double_origin_the_original_positive_recut_has_its_both_actual_observer_normal_amplitudes_tending_to_zero_with_its_own_spacetime_event R i ic c mark A h reads w wc
  exact ⟨ε,ep,W,wo,cw,T,G,tc,gc,clip,cent⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_material_section_mark_which_is_its_own_bifurcation_origin_supplies_the_actual_original_section_patch_in_the_very_same_normalized_component_frame

#print axioms EMClassification.C30RSeatEnds.at_the_true_double_origin_the_original_positive_recut_has_its_both_actual_observer_normal_amplitudes_tending_to_zero_with_its_own_spacetime_event
