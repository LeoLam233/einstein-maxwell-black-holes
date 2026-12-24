import C30RSeatEndsSingleMaterialReturns
import C30RSeatEndsSmoothFibreCoordinates
import C30RSeatEndsSmoothWholeClock
import C30RSeatEndsRegularTimeWithOwnExit
import C30RSeatEndsFiberTimeChart
import C30RSeatEndsGraphFilling
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- From the original selected signed-degree section, a pure future or past
component in its true angle atlas produces a single jointly smooth material
clock on its whole open swept sheet. It has a positive actual affine radial
derivative, full range on each ray, compact time bands and exact time
translation. Its affine parameters come from the very same physical marks
and the physical isometric angular action. -/
theorem the_smooth_actual_stationary_time_and_its_entire_inverse_on_each_pure_finite_component_use_the_very_same_smooth_physical_launch_as_its_material_exponential
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse
    let q:=fun x:C=>x.val.val.point;let e:=orientedStationaryTime up
    ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(p:M)→TVec p),
      H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
      (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
      let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
      ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ),
      letI:ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
      let d:=fun s y=>B s (P (-s) y);let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
      let U:=regularPhysicalSheetTime P d h
      IsManifold I ∞ C ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧
      (∀x (u:TangentSpace I x),u≠0→0<γ x u u) ∧
      (∀s x (u w:TangentSpace I x),γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x w)=γ x u w) ∧
      ContMDiff I STModel ∞ q ∧
      (∀i,let a:=chartAt (ℝ×ℝ) i; a i=0 ∧
            ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (q i) (L (a.symm y))) 0 ∧
            ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L (a.symm y)).1∈(extChartAt STModel (q i)).source) ∧
      (∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (e s) (L x)) (B s x) ∧
          ∀a,ActualAffineRead H (L (P s x)) (H.stationaryPhase (e s) (L x)) a→a=B s x) ∧
      ContMDiff (RModel.prod I) (RModel.prod RModel) ∞ (fun w:ℝ×C=>B w.1 w.2) ∧
      (∀y,B 0 y=(0,1)) ∧ (∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y)) ∧
      IsOpen Ω ∧ (∀w∈Ω,ContMDiffAt (RModel.prod I) RModel ∞ U w) ∧
      (∀s w,w∈Ω→U (G s w)=U w+s) ∧
      (∀y r,(r,y)∈Ω→∃v>0,HasDerivAt (fun b:ℝ=>U (b,y)) v r) ∧
      (∀lo hi:ℝ,IsCompact ((fun x:Ω=>U x.val) ⁻¹' Icc lo hi)) ∧
      ∃E:Ω≃ₜ(ℝ×C),(∀w:Ω,E w=(U w.val,w.val.2)) ∧ (∀t y,(E.symm (t,y)).val.2=y) ∧
       let K:=fun w:ℝ×C=>(E.symm w).val.1
       ContMDiff (RModel.prod I) RModel ∞ K ∧ ContMDiff I RModel ∞ (fun y=>K (0,y)) ∧
        (∀t y,(K (t,y),y)∈Ω ∧ U (K (t,y),y)=t) ∧ (∀w∈Ω,K (U w,w.2)=w.1):=by
  classical
  intro C Q q e
  obtain ⟨k,W,mk,wt,BX,P,B,man,zp,gp,pj,γpos,isom,physics,seed,actual,bz,law,bs,A,ap,advance⟩:=
    the_same_raw_finite_section_selects_one_jointly_smooth_normalized_physical_launch_at_each_angular_label_and_all_its_true_stationary_affine_returns R c up ord
  letI native:ChartedSpace (ℝ×ℝ) ↥C:=BX
  letI nativeMan:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  obtain ⟨x,xc⟩:=c.property
  have cx : connectedComponent x=C:=xc
  have comp:IsCompact C:=cx ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp comp
  letI :Nonempty C:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
  have inv(s:ℝ)(y:C):P (-s) (P s y)=y:=by rw [←gp,neg_add_cancel,zp]
  have rev(s:ℝ)(y:C):P s (P (-s) y)=y:=by rw [←gp,add_neg_cancel,zp]
  let d:=fun (s:ℝ)(y:C)=>B s (P (-s) y)
  have reach(s:ℝ)(y:C):d s (P s y)=B s y:=congrArg (B s) (inv s y)
  have dlaw(s t:ℝ)(y:C):d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y):=by
    have cancel:P (-(s+t)) (P s y)=P (-t) y:=by
      rw [←gp,show -(s+t)+s=(-t) by ring]
    change B (s+t) (P (-(s+t)) (P s y))=affinePairComposition _ _
    rw [cancel,reach,law,rev]
  have dc:Continuous (fun z:ℝ×C=>d z.1 z.2):=bs.continuous.comp (continuous_fst.prodMk (pj.continuous.comp (continuous_fst.neg.prodMk continuous_snd)))
  have base(y:C):d 0 y=(0,1):=by change B 0 (P (-0) y)=_;exact bz _
  obtain ⟨h,hs,exit,uc,shift,slope,full,band⟩:=the_same_selected_gate_for_the_actual_translating_sheet_clock_retains_its_whole_nonconstant_time_window P pj.continuous zp gp d dc (fun s y=>(actual s _).1.2.1) base dlaw A ap advance
  let Ω:=SweptAffineSet d;let U:=regularPhysicalSheetTime P d h
  have mono(y:C):StrictMonoOn (fun t:ℝ=>U (t,y)) (range (fun t:ℝ=>(d t y).1)):=by
    have yc:Continuous (fun t:ℝ=>(d t y).1):=dc.fst.comp (continuous_id.prodMk continuous_const)
    have cv:Convex ℝ (range (fun t:ℝ=>(d t y).1)):=(isPreconnected_range yc).ordConnected.convex
    apply strictMonoOn_of_deriv_pos cv
    · intro b hb;obtain ⟨_,_,hd⟩:=slope y b hb;exact hd.continuousAt.continuousWithinAt
    · intro b hb;obtain ⟨v,vp,hd⟩:=slope y b (show b∈range (fun t:ℝ=>(d t y).1) from interior_subset hb)
      rw [hd.deriv];exact vp
  have op:IsOpen Ω:=true_joint_time_graphs_with_a_filled_strict_fibre_time_have_junctionwise_open_ranges (fun t y=>(d t y).1) dc.fst U mono full
  have us(w:ℝ×C)(hw:w∈Ω):ContMDiffAt (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ U w:=by
    obtain ⟨T,tp,win⟩:=exit w hw
    have same:U=(fun z:ℝ×C=>∫s:ℝ,h (readLift (B s z.2) z.1)-clipAtPhysicalRadius 1 s):=by
      funext z;change (∫s:ℝ,h (readLift (d s (P s z.2)) z.1)-_) = _;simp_rw [reach]
    rw [same]
    apply smooth_original_material_affine_motion_and_local_time_exit_pay_a_jointly_smooth_stationary_clock_in_its_real_sheet_atlas B bs (fun s y=>(actual s y).1.2.1) h hs w T tp
    filter_upwards [win] with z hz s outside
    have data:=hz s outside
    change h (readLift (d s (P s z.2)) z.1)=_ at data
    simpa only [reach] using data
  obtain ⟨hm,he,hb⟩:=open_swept_fibres_and_their_strictly_ordered_shared_time_form_an_actual_joint_homeomorphism Ω op U uc mono (fun y r=>by
    obtain ⟨t,eq⟩:=full y r;exact ⟨(d t y).1,⟨t,rfl⟩,eq⟩)
  obtain ⟨sc,zc,rt,back,_⟩:=one_attained_sheet_clock_supplies_its_own_joint_smooth_affine_radius_and_smooth_moving_zero_section Ω U P (sweptAffineMovement P d) us slope hm he hb
  exact ⟨k,W,mk,wt,BX,P,B,h,man,zp,gp,pj,γpos,isom,physics,seed,actual,bs,bz,law,op,us,shift,slope,band,hm,he,hb,sc,zc,rt,back⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_smooth_actual_stationary_time_and_its_entire_inverse_on_each_pure_finite_component_use_the_very_same_smooth_physical_launch_as_its_material_exponential
