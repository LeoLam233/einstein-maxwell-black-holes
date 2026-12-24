import C30RSeatEndsTheActualCompactMaterialLogarithmicCylinderStaysStrictlyChronologicallyOrderedForEveryRealHeightAndMeetsEvenTheClosureOfTheOriginalSectionAtMostOnce
import C30RSeatEndsOneObserverWritesTheActualTwoMovingMaterialNormalAxesSmoothlyOnItsWholeOpenFootprintR3
import C30RSeatEndsTheActualMeasuredBoostBetweenMovingObserverAxesIsJointlySmoothInRealTimeAndAngleR5
import C30RSeatEndsOneUniformRealRadiusOnEachCompactMaterialLogStripPaysActualForwardBoostEscapeR2
import C30RSeatEndsTheTrueFiniteLogarithmicCylinderSimultaneouslySuppliesItsOriginalFlightsJointContinuityAndPhysicalTimelikeVelocitiesR5
import C30RSeatEndsOneUniformSignedNormalInverseAndTheRealBalancedBoostGiveTheActualOpenZeroTimeReferenceAndTheExactPhysicalStationaryFibreR2
import C30RSeatEndsBeforeConstantSurfaceGravityTheRealAdvancingNormalBoostAlreadyGivesOneGlobalSmoothBalancedCutAndItsFullStationaryClockR3
import C30RSeatEndsTheFullyAttainedMixedComponentIsAnOpenCompactMaterialBodyForTheActualAngularFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The physical normal coordinates of this very observer, as observed in
the actual given double mark. The scales need not be constant across angles. -/
def MaterialObserverLegReading
    (H:ClassificationInput (M:=M) (S:=S))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(l:H.originalPhysicalSeparatedDoubleSurface):Prop:=
  let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
  let A:=B l;let Y:=OriginalCornerTransversePlane A.room.axis;let p:=q l;let e:=extChartAt STModel p
  let Q:=A.room.actualAngularLipImmersion;let η:=A.room.actualDoubleAngle∘q
  let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
  ∃a b:Y→ℝ,ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧ 0<a 0 ∧ 0<b 0 ∧ η l=0 ∧ ContinuousAt η l ∧
    ∀ᶠ m:X in 𝓝 l,∀u v:ℝ,originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m))
       (fun m=>(B m).gaugedIncoming (h m)) m u v=
      (Q (η m),chartBackward p (Q (η m)) (u • (a (η m) • col true (η m))+v • (b (η m) • col false (η m))))

/-- For the actual compact angle body no recurrence, periodicity, affine rate,
gauge equation, prescribed time strip, prior extension or abstract model is
required: all of them are avoided by measuring the two moving original null
legs with one actual observer and using the original spacetime/Killing flow
at small physical radius. The escape is uniform over the entire body. -/
private theorem the_actual_material_observer_returns_its_exact_physical_mark_charts_strict_unit_logarithmic_legs_and_uniform_stationary_escape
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
          (∀m∈K,MaterialObserverLegReading H B h m) ∧
          (∃d>0,∀m∈K,∀u v:ℝ,|u|<d→|v|<d→MaterialRoomAt (fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)) (u,v,m)) ∧
          (∀L:ℝ,0<L→∀m:C,∀ᶠ z:ℝ×C in 𝓝 (0,m),0<z.1→∀t∈Icc (-L) L,
            let v:=phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))
            let f:=fun c:ℝ=>H.actualExpBase (phase z.2.val (z.1*Real.exp c) (z.1*Real.exp (-c)))
            (∃w,H.Flight 1 v w) ∧ H.actualExpBase v∈H.outside ∧
              MDifferentiableAt RModel STModel f t ∧ FutureTimelike H.g H.timeDirection (f t) (velocity f t)) ∧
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
    let lift : C → ℝ × X := fun v => (s,v.val)
    have lc : Continuous lift := (continuous_const : Continuous (fun _ : C => s)).prodMk
      (continuous_subtype_val : Continuous (Subtype.val : C → X))
    have ac : ContinuousAt (a ∘ lift) m := ContinuousAt.comp (f:=lift) (g:=a) (joint s m).continuousAt (lc.continuousAt (x:=m))
    exact ContinuousAt.comp (f:=a ∘ lift) (g:=Real.log) (Real.continuousAt_log ((gain s m.val).1.ne')) ac
  have material(L:ℝ)(Lp:0<L)(m:C):∀ᶠ z:ℝ×C in 𝓝 (0,m),0<z.1→∀t∈Icc (-L) L,
      (∃v,H.Flight 1 (phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))) v) ∧
      F z.1 (t,z.2)∈H.outside ∧ ContinuousAt (F z.1) (t,z.2) ∧
        MDifferentiableAt RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t ∧
        FutureTimelike H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ)):=by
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
      change ContinuousAt (A.room.actualDoubleAngle ∘ (fun z : C => q z.val)) y
      have inner : ContinuousAt (fun z : C => q z.val) y := qc.continuousAt
      have outer : ContinuousAt A.room.actualDoubleAngle (q y.val) := hy.1.continuousAt
      exact ContinuousAt.comp (f:=fun z : C => q z.val) (g:=A.room.actualDoubleAngle) outer inner
    have lcont(t:ℝ)(y:C)(c:ContinuousAt η y):ContinuousAt loc (t,y):=by
      have first : ContinuousAt (Prod.fst : ℝ × C → ℝ) (t,y) := continuousAt_fst
      have last : ContinuousAt (Prod.snd : ℝ × C → C) (t,y) := continuousAt_snd
      have second : ContinuousAt (η ∘ (Prod.snd : ℝ × C → C)) (t,y) := c.comp last
      exact first.prodMk second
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
    have reg' : ContinuousAt (G z.1) (loc (t,z.2)) := reg
    have combined : ContinuousAt ((G z.1) ∘ loc) (t,z.2) := ContinuousAt.comp (x:=(t,z.2)) (f:=loc) (g:=G z.1) reg' (lcont t z.2 regular)
    have genuine:ContinuousAt (F z.1) (t,z.2):=combined.congr near.symm
    refine ⟨fp,pe.symm ▸ A.inside ext,genuine,curve.symm ▸ md,?_⟩
    change FutureTimelike H.g H.timeDirection (F z.1 (t,z.2)) (mfderiv RModel STModel (fun s:ℝ=>F z.1 (s,z.2)) t (1:ℝ))
    have c:FutureTimelike H.g H.timeDirection (G z.1 (t,η z.2)) (mfderiv RModel STModel (fun s:ℝ=>G z.1 (s,η z.2)) t (1:ℝ)):=ft
    rw [curve,pe]
    exact c
  refine ⟨ch,h,hp,man,qs,ps,fun t m=>(gain t m).1,zero,add,joint,?_,?_,?_,?_⟩
  · intro m hm
    obtain ⟨a,b,da,db,pa,pb,center,read,frame⟩:=(axes m (openK ⟨m,hm,rfl⟩)).2
    exact ⟨a,b,da,db,pa,pb,center,read.continuousAt,frame⟩
  · apply genuinely_local_four_dimensional_normal_inverses_on_a_compact_zero_section_have_one_uniform_signed_square _ K compact
    intro m hm
    obtain ⟨u,v,su,sv,up,vp,center,_,frame⟩:=(axes m (openK ⟨m,hm,rfl⟩)).2
    exact a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body B h m u v su sv up vp center frame
  · intro L pos m
    filter_upwards [material L pos m] with z good
    exact fun rp t ht=>⟨(good rp t ht).1,(good rp t ht).2.1,(good rp t ht).2.2.2⟩
  · apply each_genuinely_compact_material_component_with_its_local_physical_logarithmic_tubes_forces_the_uniform_forward_escape_of_its_actual_measured_stationary_boost H x xR K compact connected invariant B h hp bc
    intro L pos m
    have zz:(0:ℝ)∈Icc (-L) L:=⟨by linarith,pos.le⟩
    filter_upwards [material L pos m] with z good
    intro rp
    refine ⟨?_,fun t ht=>?_⟩
    swap
    · obtain ⟨_,atDOC,ct,md,ft⟩:=good rp t ht
      exact ⟨atDOC,ct,md,ft.1.le,ft.2⟩
    simpa only [neg_zero,Real.exp_zero,mul_one] using (good rp 0 zz).1

/-- One genuine stationary invariant open compact body of the original
bifurcation surface.  On the SAME actual double exponential one uniformly
small geometric mean radius suffices for ALL angular marks and all
unbounded log-ratios. The inverse clock and covariant stationary translation
refer to that same normal system. No constant surface gravity or angular
period is required for this step of the branch count. -/
def OriginalMaterialOrderedNormalReference
    (H:ClassificationInput (M:=M) (S:=S))(K:TopologicalSpace.Opens H.originalPhysicalSeparatedDoubleSurface)
    (inv:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):Prop:=
  let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥K;let I:=𝓘(ℝ,ℝ×ℝ)
  let P:=H.originalDoubleKillingLabel;let q:=fun m:X=>m.val.point
  let PC:=fun (t:ℝ)(y:C)=>(⟨P t y.val,inv t y.val y.property⟩:C)
  ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
    IsManifold I ∞ X ∧ ∃(h:X→ℝ)(w:C→ℝ), (∀y,0<h y) ∧ (∀m∈K,MaterialObserverLegReading H A h m) ∧
    ContMDiff I RModel ∞ w ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>PC z.1 z.2) ∧
    let k:=fun y:X=>(A y).gaugedOutgoing (h y);let n:=fun y:X=>(A y).gaugedIncoming (h y)
    let a:=fun (t:ℝ)(m:C)=>2*H.g (q (P t m.val)) (H.framePush t (q m.val) (k m.val)) (n (P t m.val))
    let B:=fun (t:ℝ)(m:C)=>Real.log (a t m)+w m-w (PC t m)
    let phase:=originalCornerNormalPhase q k n
    let J:=fun (r l:ℝ)(m:C)=>phase m.val (r*Real.exp (l+w m)) (r*Real.exp (-(l+w m)))
    ∃(E:(ℝ×C)≃ₜ(ℝ×C))(τ:ℝ×C→ℝ)(δ:ℝ),0<δ ∧
      ContMDiff (RModel.prod I) (RModel.prod I) ∞ E ∧ ContMDiff (RModel.prod I) (RModel.prod I) ∞ E.symm ∧
      ContMDiff (RModel.prod I) RModel ∞ τ ∧ (∀s m,E (s,m)=(B s m,PC s m)) ∧
      (∀l m,E.symm (l,m)=(τ (l,m),PC (-τ (l,m)) m)) ∧
      (∀s l m,τ (l+B s m,PC s m)=τ (l,m)+s) ∧
      (∃L>0,∀l v:ℝ,∀m:C,l≤v→0≤τ (v,m)-τ (l,m) ∧ τ (v,m)-τ (l,m)≤L*(v-l)) ∧
      (∃d>0,d≤δ ∧ NativeBalancedReferenceOn H
          (fun z:ℝ×ℝ×C=>H.actualExpBase (phase z.2.2.val z.1 z.2.1)) w d) ∧
      (∀r∈Ioo 0 δ,∀l:ℝ,∀m:C,(∃v,H.Flight 1 (J r l m) v) ∧ H.actualExpBase (J r l m)∈H.outside ∧
        ∀s:ℝ,H.actualExpBase (J r (l+B s m) (PC s m))=H.flow.eval s (H.actualExpBase (J r l m))) ∧
      ∀r∈Ioo 0 δ,∀l h':ℝ,l<h'→∀m:C,
        Chronological H.g H.timeDirection (H.actualExpBase (J r l m)) (H.actualExpBase (J r h' m))

theorem the_same_compact_material_body_supplies_its_original_reference_fibre_the_actual_marked_axes_and_the_full_strictly_ordered_normal_logarithm
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (K:TopologicalSpace.Opens H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact (K:Set ↥H.originalPhysicalSeparatedDoubleSurface))
    (cn:IsConnected (K:Set ↥H.originalPhysicalSeparatedDoubleSurface))(inv:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    OriginalMaterialOrderedNormalReference H K inv A:=by
  classical
  unfold OriginalMaterialOrderedNormalReference
  intro X C I P q PC
  obtain ⟨ch,h,hp,man,_,ps,apos,a0,aadd,areg,markRead,invSquare,strips,grows⟩:=
    the_actual_material_observer_returns_its_exact_physical_mark_charts_strict_unit_logarithmic_legs_and_uniform_stationary_escape H x xR (K:Set X) kc cn inv A
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp kc
  let k:=fun m:X=>(A m).gaugedOutgoing (h m);let n:=fun m:X=>(A m).gaugedIncoming (h m)
  let a:=fun (z:ℝ×X)=>2*H.g (q (P z.1 z.2)) (H.framePush z.1 (q z.2) (k z.2)) (n (P z.1 z.2))
  let b:=fun (s:ℝ)(m:C)=>Real.log (a (s,m.val))
  let phase:=originalCornerNormalPhase q k n
  let lift:=fun z:ℝ×C=>(z.1,(z.2.val:X))
  have iv:ContMDiff I I ∞ (Subtype.val:C→X):=contMDiff_subtype_val (U:=K)
  have ls:ContMDiff (RModel.prod I) (RModel.prod I) ∞ lift:=contMDiff_fst.prodMk (iv.comp contMDiff_snd)
  have ps':ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>PC z.1 z.2):=
    (ContMDiff.subtypeVal_comp_iff (I:=RModel.prod I) (I':=I) K _).mp (ps.comp ls)
  have bs:ContMDiff (RModel.prod I) RModel ∞ (fun z:ℝ×C=>b z.1 z.2):=by
    rintro ⟨s,m⟩
    have reg : ContMDiffAt (RModel.prod I) RModel ∞ a (lift (s,m)) := areg s m
    have az:ContMDiffAt (RModel.prod I) RModel ∞ (a∘lift) (s,m):=ContMDiffAt.comp (f:=lift) (g:=a) (s,m) reg (ls (s,m))
    have lg:ContMDiffAt RModel RModel ∞ Real.log (a (s,m.val)):=
      contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (apos s m.val).ne')
    exact ContMDiffAt.comp (f:=a∘lift) (g:=Real.log) (s,m) lg az
  obtain ⟨_,pz,pg,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have zero(m:C):PC 0 m=m:=Subtype.ext (pz m.val)
  have group(t s:ℝ)(m:C):PC (t+s) m=PC t (PC s m):=Subtype.ext (pg s t m.val)
  have bz(m:C):b 0 m=0:=by
    have h0 : a (0,m.val)=1 := a0 m.val
    exact (congrArg Real.log h0).trans Real.log_one
  have sums(s t:ℝ)(m:C):b (s+t) m=b s m+b t (PC s m):=by
    change Real.log (a (s+t,m.val))=Real.log (a (s,m.val))+Real.log (a (t,P s m.val))
    have hp' : a (t+s,m.val)=a (s,m.val)*a (t,P s m.val) := aadd t s m.val
    have comm : a (s+t,m.val)=a (t+s,m.val) := congrArg (fun c:ℝ=>a (c,m.val)) (add_comm s t)
    exact (congrArg Real.log (comm.trans hp')).trans (Real.log_mul (apos s m.val).ne' (apos t (P s m.val)).ne')
  obtain ⟨T,tp,gT⟩:=grows 1
  obtain ⟨w,ws,E,τ,es,is_,ts,forward,backward,clock,bound⟩:=
    one_advance_of_a_genuine_smooth_normal_cocycle_gives_one_true_stationary_product_of_the_entire_unbounded_log_normal_line_and_its_actual_moving_angular_surface PC b ps' bs zero group bz sums ⟨T,tp,gT T le_rfl⟩
  refine ⟨ch,man,h,w,hp,markRead,ws,ps',?_⟩
  let B:=fun (s:ℝ)(m:C)=>b s m+w m-w (PC s m)
  let J:=fun (r l:ℝ)(m:C)=>phase m.val (r*Real.exp (l+w m)) (r*Real.exp (-(l+w m)))
  obtain ⟨v,hv⟩:=(isCompact_range (continuous_abs.comp ws.continuous)).bddAbove
  let L:=|v|+2
  have Lp:0<L:=by dsimp only [L];positivity
  have WL(m:C)(u:ℝ)(uI:u∈Icc 0 1):w m+u∈Icc (-L) L:=by
    have wv:|w m|≤v:=hv ⟨m,rfl⟩
    have vv:v≤|v|:=le_abs_self v
    obtain ⟨lo,hi⟩:=abs_le.mp wv
    dsimp only [L];constructor <;> linarith [uI.1,uI.2]
  let F:=fun (r t:ℝ)(m:C)=>H.actualExpBase (phase m.val (r*Real.exp t) (r*Real.exp (-t)))
  let Good:Set (ℝ×C):={z|0<z.1→((∃v',H.Flight 1 (J z.1 0 z.2) v') ∧ H.actualExpBase (J z.1 0 z.2)∈H.outside) ∧
      ∀u∈Icc (0:ℝ) 1,let c:=fun t:ℝ=>F z.1 t z.2
        MDifferentiableAt RModel STModel c (w z.2+u) ∧ FutureTimelike H.g H.timeDirection (c (w z.2+u)) (velocity c (w z.2+u))}
  have covers:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior Good:=by
    rintro ⟨r,m⟩ ⟨eq,_⟩
    have iz:r=0:=eq
    subst r
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [strips L Lp m] with z hz
    intro rp
    constructor
    · have zero: w z.2∈Icc (-L) L:=by simpa only [add_zero] using WL z.2 0 (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
      simpa only [J,zero_add] using And.intro (hz rp _ zero).1 (hz rp _ zero).2.1
    · exact fun u hu=>(hz rp _ (WL z.2 u hu)).2.2
  obtain ⟨U,V,uo,_,u0,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior covers
  obtain ⟨δ,dp,rad⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (u0 (mem_singleton (0:ℝ))))
  have good(r:ℝ)(hr:r∈Ioo 0 δ)(m:C):(r,m)∈Good:=by
    have inside:r∈U:=rad (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2)
    exact (show (r,m)∈Good from interior_subset (box ⟨inside,all (mem_univ m)⟩))
  have anchor(r:ℝ)(hr:r∈Ioo 0 δ)(m:C):(∃v',H.Flight 1 (J r 0 m) v') ∧ H.actualExpBase (J r 0 m)∈H.outside:=((good r hr m) hr.1).1
  have unit(r:ℝ)(hr:r∈Ioo 0 δ)(d:ℝ)(dp:0<d)(du:d≤1)(m:C):
      Chronological H.g H.timeDirection (H.actualExpBase (J r 0 m)) (H.actualExpBase (J r d m)):=by
    let f:=fun t:ℝ=>F r t m
    have arc(t:ℝ)(ht:t∈Icc (w m) (w m+d)):MDifferentiableAt RModel STModel f t ∧ FutureTimelike H.g H.timeDirection (f t) (velocity f t):=by
      have v:t-w m∈Icc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
      have eq:w m+(t-w m)=t:=by ring
      let S : ℝ → Prop := fun k => MDifferentiableAt RModel STModel f k ∧ FutureTimelike H.g H.timeDirection (f k) (velocity f k)
      have atRaw : S (w m+(t-w m)) := ((good r hr m) hr.1).2 _ v
      exact Eq.mp (congrArg S eq) atRaw
    have z:=a_genuine_future_timelike_real_logarithmic_subarc_strictly_orders_its_physical_endpoints H f (w m) (w m+d) (by linarith) arc
    simpa only [J,f,F,zero_add,add_comm (w m) d] using z
  obtain ⟨_,_,_,_,_,carry,_⟩:=(every_chosen_physical_registration_has_its_true_all_time_normal_system H A) h hp
  have moved(s r l:ℝ)(m:C)(v')(fly:H.Flight 1 (J r l m) v'):
      H.Flight 1 (J r (l+B s m) (PC s m)) (H.stationaryPhase s v') ∧
      H.actualExpBase (J r (l+B s m) (PC s m))=H.flow.eval s (H.actualExpBase (J r l m)):=by
    have eq:l+B s m+w (PC s m)=(l+w m)+Real.log (a (s,m.val)):=by dsimp only [B,b];ring
    have e1:Real.exp (l+B s m+w (PC s m))=Real.exp (l+w m)*a (s,m.val):=by rw [eq,Real.exp_add,Real.exp_log (apos s m.val)]
    have e2:Real.exp (-(l+B s m+w (PC s m)))=Real.exp (-(l+w m))*(a (s,m.val))⁻¹:=by
      rw [eq,neg_add,Real.exp_add,Real.exp_neg (Real.log (a (s,m.val))),Real.exp_log (apos s m.val)]
    have s1:r*Real.exp (l+B s m+w (PC s m))=a (s,m.val)*(r*Real.exp (l+w m)):=by rw [e1];ring
    have s2:r*Real.exp (-(l+B s m+w (PC s m)))=(a (s,m.val))⁻¹*(r*Real.exp (-(l+w m))):=by rw [e2];ring
    change H.Flight 1 (phase (P s m.val) _ _) _ ∧ H.actualExpBase (phase (P s m.val) _ _)=_
    rw [s1,s2]
    exact carry s m.val _ _ v' fly
  have allR:∀r∈Ioo 0 δ,∀l:ℝ,∀m:C,(∃v,H.Flight 1 (J r l m) v) ∧ H.actualExpBase (J r l m)∈H.outside ∧
      ∀s:ℝ,H.actualExpBase (J r (l+B s m) (PC s m))=H.flow.eval s (H.actualExpBase (J r l m)):=by
    intro r hr l m
    obtain ⟨⟨s,u⟩,hit⟩:=E.surjective (l,m)
    rw [forward] at hit
    have same:B s u=l:=congrArg Prod.fst hit
    have ang:PC s u=m:=congrArg Prod.snd hit
    obtain ⟨⟨v',fly⟩,ext⟩:=anchor r hr u
    have placed:=moved s r 0 u v' fly
    rw [zero_add,same,ang] at placed
    refine ⟨⟨_,placed.1⟩,placed.2.symm ▸ H.outside_stationary s ext,?_⟩
    exact fun t=>(moved t r l m _ placed.1).2
  have allOrder(r:ℝ)(hr:r∈Ioo 0 δ):∀l h':ℝ,l<h'→∀m:C,Chronological H.g H.timeDirection (H.actualExpBase (J r l m)) (H.actualExpBase (J r h' m)):=by
    have onto:∀l:ℝ,∀y:C,∃s:ℝ,∃m:C,B s m=l ∧ PC s m=y:=by
      intro l y
      obtain ⟨⟨s,m⟩,eq⟩:=E.surjective (l,y)
      rw [forward] at eq
      exact ⟨s,m,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    apply (one_original_unit_interval_of_future_logarithmic_chronology_and_the_true_moving_normal_group_order_the_whole_material_normal_cylinder_at_each_fixed_angle H PC B (fun l m=>H.actualExpBase (J r l m)) onto (fun s l m=>(allR r hr l m).2.2 s) (unit r hr) ∅ (by intro x y hx;exact False.elim hx)).1
  refine ⟨E,τ,δ,dp,es,is_,ts,forward,backward,clock,bound,?_,allR,allOrder⟩
  obtain ⟨d,hd,invS⟩:=invSquare
  obtain ⟨G,dom,_,act,_,_,_,_⟩:=
    the_genuine_smooth_moving_normal_clock_converts_the_positive_quadrant_into_one_whole_stationary_time_and_radius_chart_with_explicit_inverse_for_both_actual_axes w ws E τ PC es is_ backward
  have e₀(m:C):E (0,m)=(0,m):=by
    rw [forward]
    refine Prod.ext ?_ (zero m)
    change b 0 m+w m-w (PC 0 m)=0
    rw [bz m,zero m,zero_add,sub_self]
  let F₀:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
  have g₀(r:ℝ)(m:C):G (0,r,m)=(r*Real.exp (w m),r*Real.exp (-w m),m):=by
    rw [act]
    change (r*Real.exp ((E (0,m)).1+w (E (0,m)).2),r*Real.exp (-((E (0,m)).1+w (E (0,m)).2)),(E (0,m)).2)=_
    simp only [e₀,zero_add]
  apply the_actual_physical_moving_balance_on_its_true_open_compact_angular_body_owns_the_original_local_quotient_reference_and_its_entire_spacetime_fibre H K kc F₀ w ws.continuous G dom g₀ d δ hd dp invS
  · intro r hr m
    simpa only [F₀,J,zero_add] using (anchor r hr m).2
  · intro r hr t m
    rw [act]
    change H.actualExpBase (phase (E (t,m)).2.val (r*Real.exp ((E (t,m)).1+w (E (t,m)).2))
      (r*Real.exp (-((E (t,m)).1+w (E (t,m)).2))))=_
    rw [forward]
    simpa only [F₀,J,zero_add] using (allR r hr 0 m).2.2 t

/-- No separate compact reference body is assumed: every fully attained
component of the very same signed section supplies its actual open body,
original generator incidence, the stationary angular motion and the whole
unbounded physical normal cylinder on one single small radial interval. -/
theorem every_fully_attained_component_of_the_true_signed_section_has_the_actual_ordered_logarithmic_cylinder_over_its_own_observer_axes_and_its_locally_invertible_zero_time_reference
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖):
    let E:=edgeOf R.sectionSet;let D:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→D),
      H.IntrinsicMixedFiniteSectionMark E k ∧ IsOpen U ∧ IsOpenEmbedding b ∧
      (∀z:E,z.val.point∈H.HplusClosed∩H.HminusClosed→z∈U) ∧
      (∀s z,P s z∈U↔z∈U) ∧
      (∀z:U,∀o:D,H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 o.val↔o=b z) ∧
      ∀c:edgeComponents R.sectionSet,c.val⊆U→
       ∃j:↥c.val→D,IsOpenEmbedding j ∧ IsOpen (range j) ∧ IsCompact (range j) ∧ IsConnected (range j) ∧
         (∀z:↥c.val,∀o:D,H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 o.val↔o=j z) ∧
         ∀(A:(m:D)→H.ActualDoubleAxisMark m.val),
          ∃(K:TopologicalSpace.Opens D)(inv:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K),
            (K:Set D)=range j ∧ OriginalMaterialOrderedNormalReference H K inv A:=by
  classical
  unfold OriginalMaterialOrderedNormalReference
  intro E D
  obtain ⟨P,k,U,b,marks,uo,op,db,pu,inc,fam⟩:=
    every_fully_attained_component_of_the_same_degree_one_section_is_one_genuine_open_compact_connected_material_body_in_the_actual_stationary_bifurcation_surface R
  refine ⟨P,k,U,b,marks,uo,op,db,pu,inc,?_⟩
  intro c incl
  obtain ⟨j,je,opened,kom,conn,rel,_,_,inv⟩:=fam c incl
  refine ⟨j,je,opened,kom,conn,rel,?_⟩
  intro A
  let K:TopologicalSpace.Opens D:=⟨range j,opened⟩
  exact ⟨K,inv,rfl,the_same_compact_material_body_supplies_its_original_reference_fibre_the_actual_marked_axes_and_the_full_strictly_ordered_normal_logarithm H x xR K kom conn inv A⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_fully_attained_component_of_the_true_signed_section_has_the_actual_ordered_logarithmic_cylinder_over_its_own_observer_axes_and_its_locally_invertible_zero_time_reference
