import C30RSeatEndsAnOrdinaryPointOfTheRealSectionOnAMaterialAxisIsAtAStrictlyPositiveAffineRadiusInEveryObserverAndItsTrueTerminalNullTangentCrossesTheSamePhysicalDefiningFunctionR5
import C30RSeatEndsTod6.C30RSeatEndsAnOrdinaryTransverseRootOnAnActualFiniteAxisHasContinuousNearbyPositiveRecutsAndConvergesToItsOriginalBoundaryPointWithoutABoundedLogClockR3
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
open Function Filter Set Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private def ordinaryBalancedAxes {C:Type*}(b:Bool)(z:(ℝ×C)×ℝ):ℝ×ℝ×C:=
  if b then (z.2,z.1.1^2/z.2,z.1.2) else (z.1.1^2/z.2,z.2,z.1.2)

private def ordinaryBalancedHeight {C:Type*}(b:Bool)(w:C→ℝ)(r s:ℝ)(c:C):ℝ:=
  (if b then Real.log (s/r) else -Real.log (s/r))-w c

private theorem ordinary_balanced_axis_coordinates {C:Type*}(b:Bool)(w:C→ℝ)(r s:ℝ)(c:C)(rp:0<r)(sp:0<s):
    let t:=ordinaryBalancedHeight b w r s c
    ordinaryBalancedAxes b ((r,c),s)=(r*Real.exp (t+w c),r*Real.exp (-(t+w c)),c):=by
  intro t
  have e:Real.exp (Real.log (s/r))=s/r:=Real.exp_log (div_pos sp rp)
  have n:Real.exp (-Real.log (s/r))=(s/r)⁻¹:=by rw [Real.exp_neg,e]
  have a:r*(s/r)=s:=by field_simp [rp.ne']
  have k:r*(s/r)⁻¹=r^2/s:=by field_simp [rp.ne',sp.ne'] <;> ring
  cases b <;> simp only [ordinaryBalancedAxes,ordinaryBalancedHeight,t,Bool.false_eq_true,ite_false,ite_true,sub_add_cancel,neg_neg,e,n,a,k]

private theorem ca_ordinary_balanced_axes {C:Type*}[TopologicalSpace C](b:Bool)(z:(ℝ×C)×ℝ)(nz:z.2≠0):
    ContinuousAt (ordinaryBalancedAxes b) z:=by
  have c:ContinuousAt (fun w:(ℝ×C)×ℝ=>w.1.1^2/w.2) z:=((continuousAt_fst.comp continuousAt_fst).pow 2).div continuousAt_snd nz
  cases b
  · exact c.prodMk (continuousAt_snd.prodMk (continuousAt_snd.comp continuousAt_fst))
  · exact continuousAt_snd.prodMk (c.prodMk (continuousAt_snd.comp continuousAt_fst))

/-- For the ACTUAL R20 ordinary label, which lies a positive affine
distance from its true bifurcation foot on this attained component, the
physical outward cut has a unique continuous height at positive radii.
The true spacetime event tends to its own original marked event at the
boundary. Both sides of this construction use the same observer as
the component's ordered logarithmic cylinder. No uniform bound for
the height at r=0 is used or obtained. -/
theorem the_actual_two_material_normal_amplitudes_of_an_ordinary_positive_recut_converge_to_its_own_finite_outgoing_or_incoming_axis_point_in_the_original_spacetime_inverse_room
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    (l:edgeOf R.sectionSet)(ord:l.val.point∉H.HplusClosed∩H.HminusClosed)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(c:C)
    (origin:H.OriginalSignedCutRayOrigin (mk l).1 (mk l).2 (i c).val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(w:C→ℝ)(wc:Continuous w)(δ:ℝ)(dp:0<δ):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let phase:=originalCornerNormalPhase q (fun m=>(A m).gaugedOutgoing (h m)) (fun m=>(A m).gaugedIncoming (h m))
    let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r t:ℝ)(y:C)=>F (r*Real.exp (t+w y),r*Real.exp (-(t+w y)),y)
    (∀u v:ℝ,u*v=0→MaterialRoomAt F (u,v,c))→
    (∀r∈Ioo 0 δ,∀t:ℝ,∀y:C,J r t y∈H.outside)→
    (∀r∈Ioo 0 δ,∀a b:ℝ,a<b→∀y:C,Chronological H.g H.timeDirection (J r a y) (J r b y))→
    ∃ε>0,∃V:Set C,IsOpen V ∧ c∈V ∧ ∃T:ℝ×C→ℝ,
       ContinuousOn T (Ioo 0 ε ×ˢ V) ∧
       ContinuousOn (fun z:ℝ×C=>J z.1 (T z) z.2) (Ioo 0 ε ×ˢ V) ∧
       (∀z∈Ioo 0 ε ×ˢ V,J z.1 (T z) z.2∈(Subtype.val:H.outside→M) '' R.sectionSet) ∧
       Tendsto (fun z:ℝ×C=>J z.1 (T z) z.2) (𝓝[Ioi (0:ℝ) ×ˢ univ] (0,c)) (𝓝 l.val.point) ∧
       ∃u v:ℝ,u*v=0 ∧ MaterialRoomAt F (u,v,c) ∧ F (u,v,c)=l.val.point ∧
         Tendsto (fun z:ℝ×C=>(z.1*Real.exp (T z+w z.2),z.1*Real.exp (-(T z+w z.2)),z.2))
           (𝓝[Ioi (0:ℝ) ×ˢ univ] (0,c)) (𝓝 (u,v,c)):=by
  classical
  intro X q phase F J axes outside order
  let b:=(mk l).1;let B:=ℝ×C;let p:=l.val.point;let z₀:B:=(0,c)
  let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
  let Z:=fun s:ℝ=>H.actualExpBase (q (i c),s • (if b then (A (i c)).gaugedOutgoing (h (i c)) else (A (i c)).gaugedIncoming (h (i c))))
  obtain ⟨r₀,pos,_,_,_,_,event,_,rate⟩:=
    an_ordinary_event_of_the_original_signed_section_reached_from_a_real_double_origin_is_on_the_positive_axis_of_every_registered_frame_with_its_actual_nonzero_transverse_affine_derivative R marks l ord (i c) origin (A (i c)) (h (i c)) (hp (i c))
  let χ:=ordinaryBalancedAxes (C:=C) b
  let U:=F∘χ
  have axis(s:ℝ):U (z₀,s)=Z s:=by
    change F (χ (z₀,s))=Z s
    cases eb:b
    · have xy:χ (z₀,s)=((0:ℝ),s,c):=by simp [χ,ordinaryBalancedAxes,z₀,eb]
      rw [xy];simp only [F,Z,phase,originalCornerNormalPhase,eb,Bool.false_eq_true,ite_false,zero_smul,zero_add]
    · have xy:χ (z₀,s)=(s,(0:ℝ),c):=by simp [χ,ordinaryBalancedAxes,z₀,eb]
      rw [xy];simp only [F,Z,phase,originalCornerNormalPhase,eb,ite_true,zero_smul,add_zero]
  have pon:U (z₀,r₀)=p:=(axis r₀).trans event
  have onAxis:(χ (z₀,r₀)).1*(χ (z₀,r₀)).2.1=0:=by
    cases e:b <;> simp [χ,ordinaryBalancedAxes,z₀,e]
  have foot:(χ (z₀,r₀)).2.2=c:=by cases e:b <;> simp [χ,ordinaryBalancedAxes,z₀,e]
  have coord:((χ (z₀,r₀)).1,(χ (z₀,r₀)).2.1,c)=χ (z₀,r₀):=Prod.ext rfl (Prod.ext rfl foot.symm)
  have native:MaterialRoomAt F (χ (z₀,r₀)):=coord ▸ axes _ _ onAxis
  obtain ⟨G,gs,Gread⟩:=native
  have χC:=ca_ordinary_balanced_axes b (z₀,r₀) pos.ne'
  have cBase:ContinuousAt U (z₀,r₀):=by
    have ff:ContinuousAt F (χ (z₀,r₀)):=(G.continuousAt gs).congr_of_eventuallyEq Gread
    exact ff.comp χC
  have around:Tendsto U (𝓝 (z₀,r₀)) (𝓝 p):=pon ▸ cBase.tendsto
  obtain ⟨_,_,_,faces⟩:=R.mixed
  obtain ⟨_,_,face,side,N,_,_,germ,no,center,_,graph,_⟩:=faces l
  have o:l.val.point∈H.Hplus ∨ l.val.point∈H.Hminus:=by
    have g:=(marks l).2.2.2 ord
    cases e:(mk l).1
    · rw [e] at g
      exact Or.inr ⟨H.horizonTimeReverse_future_horizon ▸ g.1.1,H.horizonTimeReverse_chronoFuture ▸ g.1.2⟩
    · rw [e] at g;exact Or.inl g.1
  have full:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ o l.val rfl
  have sideRead:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l.val H.outside side full germ
  let f:=face.rho∘U
  have rhoC:∀ᶠ y in 𝓝 p,ContinuousAt face.rho y:=
    ((contMDiffAt_iff_contMDiffAt_nhds (n:=1) (by simp)).mp (face.rho_smooth.of_le (by simp))).mono (fun _ v=>v.continuousAt)
  let D:Set B:=Ioi (0:ℝ) ×ˢ univ
  let good:Set (B×ℝ):={z|0<z.2 ∧ z.1.1<δ ∧ ContinuousAt U z ∧ ContinuousAt f z ∧
    (0<z.1.1→(U z∈S₁ ↔ f z=0))}
  have near:good∈𝓝 (z₀,r₀):=by
    have posN:∀ᶠ z:B×ℝ in 𝓝 (z₀,r₀),0<z.2:=continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds pos)
    have radN:∀ᶠ z:B×ℝ in 𝓝 (z₀,r₀),z.1.1<δ:=(continuous_fst.comp continuous_fst).continuousAt.tendsto.eventually (Iio_mem_nhds dp)
    filter_upwards [posN,radN,χC.tendsto.eventually (G.open_source.mem_nhds gs),χC.tendsto.eventually (eventually_eventually_nhds.mpr Gread),around.eventually rhoC,around.eventually sideRead.1,around.eventually (no.mem_nhds center)] with z zp zr gx gc ρc sideR nu
    have cu:ContinuousAt U z:=((G.continuousAt gx).congr_of_eventuallyEq gc).comp (ca_ordinary_balanced_axes b z zp.ne')
    refine ⟨zp,zr,cu,ρc.comp cu,?_⟩
    intro rp
    have written:U z=J z.1.1 (ordinaryBalancedHeight b w z.1.1 z.2 z.1.2) z.1.2:=congrArg F (ordinary_balanced_axis_coordinates b w z.1.1 z.2 z.1.2 rp zp)
    have out:U z∈H.outside:=written.symm ▸ outside _ ⟨rp,zr⟩ _ _
    have eq:=graph (⟨U z,out⟩:H.outside) ⟨nu,sideR.mp out⟩
    constructor
    · rintro ⟨y,ry,e⟩
      have same:y=⟨U z,out⟩:=Subtype.ext e
      exact eq.mp (same ▸ ry)
    · intro z0;exact ⟨⟨U z,out⟩,eq.mpr z0,rfl⟩
  let O:=interior good
  have zs:(z₀,r₀)∈O:=mem_interior_iff_mem_nhds.mpr near
  have fGood:ContinuousOn f O:=fun z hz=>(show z∈good from interior_subset hz).2.2.2.1.continuousWithinAt
  have f0:f (z₀,r₀)=0:=by change face.rho (U (z₀,r₀))=0;rw [pon];exact face.rho_zero
  have fder:fderiv ℝ (fun s:ℝ=>f (z₀,s)) r₀ 1≠0:=by
    have eq:(fun s:ℝ=>f (z₀,s))=face.rho∘Z:=funext (fun s=>congrArg face.rho (axis s))
    rw [eq]
    exact rate face.rho (face.rho_smooth.mdifferentiableAt (by simp)) face.tangent_positive
  have free:= (H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1
  have un:∀z∈D,∀a v:ℝ,(z,a)∈O→(z,v)∈O→f (z,a)=0→f (z,v)=0→a=v:=by
    intro z zd a v ag vg a0 v0
    have A:(z,a)∈good:=interior_subset ag
    have V:(z,v)∈good:=interior_subset vg
    have rp:0<z.1:=zd.1
    let t:=fun s=>ordinaryBalancedHeight b w z.1 s z.2
    have ac:=ordinary_balanced_axis_coordinates b w z.1 a z.2 rp A.1
    have vc:=ordinary_balanced_axis_coordinates b w z.1 v z.2 rp V.1
    have eqa:U (z,a)=J z.1 (t a) z.2:=congrArg F ac
    have cuta:J z.1 (t a) z.2∈closure S₁:=by
      rw [←eqa];exact subset_closure ((A.2.2.2.2 rp).mpr a0)
    have eqv:U (z,v)=J z.1 (t v) z.2:=congrArg F vc
    have cutv:J z.1 (t v) z.2∈closure S₁:=by
      rw [←eqv];exact subset_closure ((V.2.2.2.2 rp).mpr v0)
    have same:t a=t v:=by
      rcases lt_trichotomy (t a) (t v) with lt|same|gt
      · exact False.elim (free _ cuta _ cutv (order _ ⟨rp,A.2.1⟩ _ _ lt _))
      · exact same
      · exact False.elim (free _ cutv _ cuta (order _ ⟨rp,A.2.1⟩ _ _ gt _))
    have e:χ (z,a)=χ (z,v):=by
      change χ (z,a)=(z.1*Real.exp (t a+w z.2),z.1*Real.exp (-(t a+w z.2)),z.2) at ac
      change χ (z,v)=(z.1*Real.exp (t v+w z.2),z.1*Real.exp (-(t v+w z.2)),z.2) at vc
      rw [ac,vc,same]
    cases eb:b
    · exact (show (χ (z,a)).2.1=(χ (z,v)).2.1 from congrArg (fun x:ℝ×ℝ×C=>x.2.1) e) |> fun h=>by simpa only [χ,ordinaryBalancedAxes,eb,Bool.false_eq_true,ite_false] using h
    · exact (show (χ (z,a)).1=(χ (z,v)).1 from congrArg Prod.fst e) |> fun h=>by simpa only [χ,ordinaryBalancedAxes,eb,ite_true] using h
  obtain ⟨N₀,N₀o,base,s,sc,root,limit⟩:=
    a_continuous_original_scalar_near_one_transverse_axis_root_and_single_valued_positive_fibres_determine_a_continuous_positive_recut_with_its_prescribed_limit D z₀ r₀ f O isOpen_interior zs fGood f0 fder un
  obtain ⟨I,inI,L,inL,prod⟩:=mem_nhds_prod_iff.mp (N₀o.mem_nhds base)
  obtain ⟨ε,εp,intv⟩:=Metric.mem_nhds_iff.mp inI
  obtain ⟨V,vL,vo,cv⟩:=mem_nhds_iff.mp inL
  let Rg:Set B:=Ioo 0 ε ×ˢ V
  have exist(z:B)(zr:z∈Rg):z∈D∩N₀:=⟨⟨zr.1.1,mem_univ _⟩,prod ⟨intv (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos zr.1.1];exact zr.1.2),vL zr.2⟩⟩
  let T:=fun z:B=>ordinaryBalancedHeight b w z.1 (s z) z.2
  let Ψ:=fun z:B=>J z.1 (T z) z.2
  have rep(z:B)(zr:z∈D∩N₀):Ψ z=U (z,s z) ∧ Ψ z∈S₁:=by
    have hit:=root z zr
    have ready:(z,s z)∈good:=interior_subset hit.1
    have eq:U (z,s z)=Ψ z:=congrArg F (ordinary_balanced_axis_coordinates b w z.1 (s z) z.2 zr.1.1 ready.1)
    exact ⟨eq.symm,eq ▸ (ready.2.2.2.2 zr.1.1).mpr hit.2⟩
  have ro:IsOpen Rg:=isOpen_Ioo.prod vo
  refine ⟨ε,εp,V,vo,cv,T,?_,?_,fun z zr=>(rep z (exist z zr)).2,?_,?_⟩
  · intro z zr
    have zs:=exist z zr
    have sd:ContinuousWithinAt s Rg z:=(sc z zs).mono (fun y yr=>exist y yr)
    have spos:0<s z:=(show (z,s z)∈good from interior_subset (root z zs).1).1
    have dL:ContinuousWithinAt (fun y:B=>Real.log (s y/y.1)) Rg z:=
      ContinuousAt.comp_continuousWithinAt (f:=fun y:B=>s y/y.1) (g:=Real.log) (Real.continuousAt_log (div_pos spos zr.1.1).ne') (sd.div continuous_fst.continuousAt.continuousWithinAt zr.1.1.ne')
    cases eb:b <;> simp only [T,ordinaryBalancedHeight,eb,Bool.false_eq_true,ite_false,ite_true]
    · exact dL.neg.sub (wc.comp continuous_snd).continuousAt.continuousWithinAt
    · exact dL.sub (wc.comp continuous_snd).continuousAt.continuousWithinAt
  · intro z zr
    have zs:=exist z zr
    have sd:ContinuousAt s z:=(sc z zs).continuousAt (((isOpen_Ioi.prod isOpen_univ).inter N₀o).mem_nhds zs)
    have cu:ContinuousAt U (z,s z):=(show (z,s z)∈good from interior_subset (root z zs).1).2.2.1
    apply ContinuousAt.continuousWithinAt
    have joined:ContinuousAt (U ∘ (fun y:B=>(y,s y))) z:=ContinuousAt.comp (f:=fun y:B=>(y,s y)) (g:=U) cu (continuousAt_id.prodMk sd)
    apply joined.congr_of_eventuallyEq
    filter_upwards [ro.mem_nhds zr] with y yr
    exact (rep y (exist y yr)).1
  · have iid:Tendsto (id:B→B) (𝓝[D] z₀) (𝓝 z₀):=tendsto_id.mono_left nhdsWithin_le_nhds
    have pp:Tendsto (fun z:B=>(z,s z)) (𝓝[D] z₀) (𝓝 (z₀,r₀)):=iid.prodMk_nhds limit
    apply (around.comp pp).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (N₀o.mem_nhds base)] with z zd zn
    exact (rep z ⟨zd,zn⟩).1.symm

  · refine ⟨(χ (z₀,r₀)).1,(χ (z₀,r₀)).2.1,onAxis,axes _ _ onAxis,?_,?_⟩
    · exact (congrArg F coord).trans pon
    · rw [coord]
      have iid:Tendsto (id:B→B) (𝓝[D] z₀) (𝓝 z₀):=tendsto_id.mono_left nhdsWithin_le_nhds
      have pp:Tendsto (fun z:B=>(z,s z)) (𝓝[D] z₀) (𝓝 (z₀,r₀)):=iid.prodMk_nhds limit
      apply (χC.tendsto.comp pp).congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (N₀o.mem_nhds base)] with z zd zn
      have posS:0<s z:=(show (z,s z)∈good from interior_subset (root z ⟨zd,zn⟩).1).1
      exact ordinary_balanced_axis_coordinates b w z.1 (s z) z.2 zd.1 posS

/-- The original event-only interface is the projection of the stronger
same-witness material normal trace. -/
theorem any_attained_ordinary_point_of_the_original_section_produces_its_actual_positive_height_and_its_physical_boundary_limit_in_the_same_material_observer_as_the_double_point_patches
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    (l:edgeOf R.sectionSet)(ord:l.val.point∉H.HplusClosed∩H.HminusClosed)
    {C:Type*}[TopologicalSpace C](i:C→H.originalPhysicalSeparatedDoubleSurface)(c:C)
    (origin:H.OriginalSignedCutRayOrigin (mk l).1 (mk l).2 (i c).val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(w:C→ℝ)(wc:Continuous w)(δ:ℝ)(dp:0<δ):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let phase:=originalCornerNormalPhase q (fun m=>(A m).gaugedOutgoing (h m)) (fun m=>(A m).gaugedIncoming (h m))
    let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r t:ℝ)(y:C)=>F (r*Real.exp (t+w y),r*Real.exp (-(t+w y)),y)
    (∀u v:ℝ,u*v=0→MaterialRoomAt F (u,v,c))→
    (∀r∈Ioo 0 δ,∀t:ℝ,∀y:C,J r t y∈H.outside)→
    (∀r∈Ioo 0 δ,∀a b:ℝ,a<b→∀y:C,Chronological H.g H.timeDirection (J r a y) (J r b y))→
    ∃ε>0,∃V:Set C,IsOpen V ∧ c∈V ∧ ∃T:ℝ×C→ℝ,
       ContinuousOn T (Ioo 0 ε ×ˢ V) ∧
       ContinuousOn (fun z:ℝ×C=>J z.1 (T z) z.2) (Ioo 0 ε ×ˢ V) ∧
       (∀z∈Ioo 0 ε ×ˢ V,J z.1 (T z) z.2∈(Subtype.val:H.outside→M) '' R.sectionSet) ∧
       Tendsto (fun z:ℝ×C=>J z.1 (T z) z.2) (𝓝[Ioi (0:ℝ) ×ˢ univ] (0,c)) (𝓝 l.val.point):=by
  intro X q phase F J axes outside order
  obtain ⟨ε,ep,V,vo,vc,T,tc,gc,cut,limit,_⟩:=
    the_actual_two_material_normal_amplitudes_of_an_ordinary_positive_recut_converge_to_its_own_finite_outgoing_or_incoming_axis_point_in_the_original_spacetime_inverse_room R marks l ord i c origin A h hp w wc δ dp axes outside order
  exact ⟨ε,ep,V,vo,vc,T,tc,gc,cut,limit⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_attained_ordinary_point_of_the_original_section_produces_its_actual_positive_height_and_its_physical_boundary_limit_in_the_same_material_observer_as_the_double_point_patches

#print axioms EMClassification.C30RSeatEnds.the_actual_two_material_normal_amplitudes_of_an_ordinary_positive_recut_converge_to_its_own_finite_outgoing_or_incoming_axis_point_in_the_original_spacetime_inverse_room
