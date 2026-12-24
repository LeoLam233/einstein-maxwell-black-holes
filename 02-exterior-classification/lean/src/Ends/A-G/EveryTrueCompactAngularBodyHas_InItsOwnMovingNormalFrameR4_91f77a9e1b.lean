import C30RSeatEndsOneObserverWritesTheActualTwoMovingMaterialNormalAxesSmoothlyOnItsWholeOpenFootprintR3
import C30RSeatEndsTheActualMeasuredBoostBetweenMovingObserverAxesIsJointlySmoothInRealTimeAndAngleR5
import C30RSeatEndsOneUniformRealRadiusOnEachCompactMaterialLogStripPaysActualForwardBoostEscapeR2
import C30RSeatEndsTheTrueFiniteLogarithmicCylinderSimultaneouslySuppliesItsOriginalFlightsJointContinuityAndPhysicalTimelikeVelocitiesR5
open Set Function Metric Filter Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- For the actual compact angle body no recurrence, periodicity, affine rate,
gauge equation, prescribed time strip, prior extension or abstract model is
required: all of them are avoided by measuring the two moving original null
legs with one actual observer and using the original spacetime/Killing flow
at small physical radius. The escape is uniform over the entire body. -/
theorem any_genuinely_compact_connected_stationary_invariant_body_of_the_true_original_double_material_surface_has_one_smooth_physical_boost_with_uniform_forward_logarithmic_escape_and_no_supplied_tubes
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (K:Set H.originalPhysicalSeparatedDoubleSurface)(compact:IsCompact K)(connected:IsConnected K)
    (invariant:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,ℝ×ℝ);let C:=↥K
    let q:=fun m:X=>m.val.point;let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
      ∃h:X→ℝ,(∀m,0<h m) ∧ IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧
        ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>P z.1 z.2) ∧
        let k:=fun m:X=>(B m).gaugedOutgoing (h m);let n:=fun m:X=>(B m).gaugedIncoming (h m)
        let a:=fun (z:ℝ×X)=>2*H.g (q (P z.1 z.2)) (H.framePush z.1 (q z.2) (k z.2)) (n (P z.1 z.2))
        let phase:=originalCornerNormalPhase q k n
        (∀t m,0<a (t,m)) ∧ (∀m,a (0,m)=1) ∧ (∀t s m,a (t+s,m)=a (s,m)*a (t,P s m)) ∧
          (∀t (m:C),ContMDiffAt (RModel.prod I) RModel ∞ a (t,m.val)) ∧
          (∀L:ℝ,0<L→∀m:C,∀ᶠ z:ℝ×C in 𝓝 (0,m),0<z.1→∀t∈Icc (-L) L,
            let v:=phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))
            (∃w,H.Flight 1 v w) ∧ H.actualExpBase v∈H.outside) ∧
            ∀v:ℝ,∃T>0,∀t,T≤t→∀m:C,v<Real.log (a (t,m.val)):=by
  classical
  intro X I C q P
  obtain ⟨ch,O,W,h,man,qs,ps,_,_,openK,_,hp,_,boost,axes⟩:=
    there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family H K compact B
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  let k:=fun m:X=>(B m).gaugedOutgoing (h m);let n:=fun m:X=>(B m).gaugedIncoming (h m)
  let phase:=originalCornerNormalPhase q k n
  let a:=fun (z:ℝ×X)=>2*H.g (q (P z.1 z.2)) (H.framePush z.1 (q z.2) (k z.2)) (n (P z.1 z.2))
  let b:=fun (s:ℝ)(m:C)=>Real.log (a (s,m.val))
  let F:=fun (r:ℝ)(w:ℝ×C)=>H.actualExpBase (phase w.2.val (r*Real.exp w.1) (r*Real.exp (-w.1)))
  obtain ⟨_,gain,zero,add,_⟩:=boost h hp
  have phys:∀t z,q (P t z)=H.flow.eval t (q z):=fun _ _=>rfl
  have joint(t:ℝ)(m:C):ContMDiffAt (RModel.prod I) RModel ∞ a (t,m.val):=by
    let V:=q ⁻¹' O
    have go:=the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n V qs ps phys (fun m hm=>(axes m hm).1)
    exact go (t,m.val) (openK ⟨m.val,m.property,rfl⟩) (openK ⟨P t m.val,invariant t _ m.property,rfl⟩)
  have bc(s:ℝ):Continuous (b s):=by
    rw [continuous_iff_continuousAt];intro m
    have source : ContinuousAt (fun v:C=>(s,v.val)) m :=
      (show Continuous (fun v:C=>(s,v.val)) from continuous_const.prodMk continuous_subtype_val).continuousAt
    have ac:ContinuousAt (fun v:C=>a (s,v.val)) m:=(joint s m).continuousAt.comp_of_eq source rfl
    have lg:ContinuousAt Real.log (a (s,m.val)):=Real.continuousAt_log ((gain s m.val).1.ne')
    exact ContinuousAt.comp_of_eq (g:=Real.log) (f:=fun v:C=>a (s,v.val)) lg ac rfl
  have material(L:ℝ)(Lp:0<L)(m:C):∀ᶠ z:ℝ×C in 𝓝 (0,m),0<z.1→∀t∈Icc (-L) L,
      (∃v,H.Flight 1 (phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))) v) ∧
      F z.1 (t,z.2)∈H.outside ∧ ContinuousAt (F z.1) (t,z.2) ∧
        MDifferentiableAt RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t ∧
        FutureCausal H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ)):=by
    let Kt:=Icc (-L) L
    let A:=B m.val;let p:=q m.val;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let Q:=A.room.actualAngularLipImmersion
    let η:=fun z:C=>A.room.actualDoubleAngle (q z.val)
    let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    obtain ⟨u,v,du,dv,up,vp,η0,_,frame⟩:=(axes m.val (openK ⟨m.val,m.property,rfl⟩)).2
    let E:=ℝ×ℝ×Y
    let Φ:=fun z:E=>(Q z.2.2,chartBackward p (Q z.2.2) (z.1 • col true z.2.2+z.2.1 • col false z.2.2))
    let Z:=fun (r:ℝ)(w:ℝ×Y)=>(r*(u w.2*Real.exp w.1),r*(v w.2*Real.exp (-w.1)),w.2)
    let G:=fun (r:ℝ)(w:ℝ×Y)=>H.actualExpBase (Φ (Z r w))
    let loc:=fun w:ℝ×C=>(w.1,η w.2)
    have qc:Continuous (fun z:C=>q z.val):=qs.continuous.comp continuous_subtype_val
    obtain ⟨_,_,_,ang⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
    have ηsmooth:∀ᶠ y:C in 𝓝 m,ContinuousAt η y:=by
      filter_upwards [(qc.tendsto m).eventually ang] with y hy
      exact hy.1.continuousAt.comp_of_eq (show ContinuousAt (fun z:C=>q z.val) y from qc.continuousAt) rfl
    have lcont(t:ℝ)(y:C)(c:ContinuousAt η y):ContinuousAt loc (t,y):=by
      have cc : ContinuousAt (fun w:ℝ×C=>η w.2) (t,y) := c.comp_of_eq (show ContinuousAt (@Prod.snd ℝ C) (t,y) from continuousAt_snd) rfl
      exact (show ContinuousAt (@Prod.fst ℝ C) (t,y) from continuousAt_fst).prodMk cc
    have atzero:loc (0,m)=0:=Prod.ext rfl η0
    have tt:Tendsto loc (𝓝 ((0:ℝ),m)) (𝓝 0):=atzero ▸ (lcont 0 m ηsmooth.self_of_nhds).tendsto
    have equal:∀ᶠ y:C in 𝓝 m,∀r t:ℝ,phase y.val (r*Real.exp t) (r*Real.exp (-t))=Φ (Z r (t,η y)):=by
      filter_upwards [(continuous_subtype_val.tendsto m).eventually frame] with y eq
      intro r t
      have q':=eq (r*Real.exp t) (r*Real.exp (-t))
      change phase y.val (r*Real.exp t) (r*Real.exp (-t))=(Q (η y),chartBackward p (Q (η y))
        ((r*Real.exp t) • (u (η y) • col true (η y))+(r*Real.exp (-t)) • (v (η y) • col false (η y)))) at q'
      rw [q']
      change (_,_)=(_,chartBackward p (Q (η y)) ((r*(u (η y)*Real.exp t)) • col true (η y)+(r*(v (η y)*Real.exp (-t))) • col false (η y)))
      rw [smul_smul,smul_smul,show r*Real.exp t*u (η y)=r*(u (η y)*Real.exp t) by ring,
        show r*Real.exp (-t)*v (η y)=r*(v (η y)*Real.exp (-t)) by ring]
    have physical:=on_every_compact_logarithmic_time_strip_the_actual_native_double_exponential_owns_its_original_flights_joint_continuity_and_genuinely_future_timelike_clock_in_spacetime A u v du dv up vp Kt isCompact_Icc
    have yp:Tendsto (Prod.snd:ℝ×C→C) (𝓝 ((0:ℝ),m)) (𝓝 m):=continuous_snd.tendsto _
    filter_upwards [tt.eventually physical,yp.eventually (eventually_eventually_nhds.mpr equal),yp.eventually ηsmooth] with z strip germ regular
    intro pos t ht
    obtain ⟨fly,ext,reg,md,ft⟩:=strip pos t ht
    have fp:∃v,H.Flight 1 (phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))) v:=
      (germ.self_of_nhds z.1 t).symm ▸ fly
    have ea(w:ℝ×C)(hit:∀r s:ℝ,phase w.2.val (r*Real.exp s) (r*Real.exp (-s))=Φ (Z r (s,η w.2))):F z.1 w=G z.1 (loc w):=congrArg H.actualExpBase (hit z.1 w.1)
    have pe:F z.1 (t,z.2)=G z.1 (t,η z.2):=ea _ germ.self_of_nhds
    have near:F z.1=ᶠ[𝓝 (t,z.2)](G z.1)∘loc:=by
      filter_upwards [(continuous_snd.tendsto (t,z.2)).eventually germ] with w hw;exact ea w hw
    have curve:(fun a:ℝ=>F z.1 (a,z.2))=(fun a:ℝ=>G z.1 (a,η z.2)):=funext (fun s=>ea (s,z.2) germ.self_of_nhds)
    have rg : ContinuousAt (G z.1) (t,η z.2) := reg
    have composed : ContinuousAt ((G z.1)∘loc) (t,z.2) := ContinuousAt.comp_of_eq (g:=G z.1) (f:=loc) rg (lcont t z.2 regular) rfl
    have genuine:ContinuousAt (F z.1) (t,z.2):=composed.congr near.symm
    refine ⟨fp,pe.symm ▸ A.inside ext,genuine,curve.symm ▸ md,?_⟩
    change FutureCausal H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ))
    have c:FutureCausal H.g H.timeDirection (G z.1 (t,η z.2)) (mfderiv RModel STModel (fun s:ℝ=>G z.1 (s,η z.2)) t (1:ℝ)):=⟨ft.1.le,ft.2⟩
    rw [curve,pe]
    exact c
  refine ⟨ch,h,hp,man,qs,ps,fun t m=>(gain t m).1,zero,add,joint,?_,?_⟩
  · intro L pos m
    filter_upwards [material L pos m] with z good
    exact fun rp t ht=>⟨(good rp t ht).1,(good rp t ht).2.1⟩
  · apply each_genuinely_compact_material_component_with_its_local_physical_logarithmic_tubes_forces_the_uniform_forward_escape_of_its_actual_measured_stationary_boost H x xR K compact connected invariant B h hp bc
    intro L pos m
    have zz:(0:ℝ)∈Icc (-L) L:=⟨by linarith,pos.le⟩
    filter_upwards [material L pos m] with z good
    intro rp
    refine ⟨?_,fun t ht=>(good rp t ht).2⟩
    simpa only [neg_zero,Real.exp_zero,mul_one] using (good rp 0 zz).1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_genuinely_compact_connected_stationary_invariant_body_of_the_true_original_double_material_surface_has_one_smooth_physical_boost_with_uniform_forward_logarithmic_escape_and_no_supplied_tubes
