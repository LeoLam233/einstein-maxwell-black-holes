import C30RSeatEndsTheTruePeriodAdvanceOfEachGenuineMixedOrdinaryCutIsPositiveAndSmoothInItsOwnScreenAndDeterminesItsActualStrictlyPositiveAffineOriginAtThatCutR4
import C30RSeatEndsTheSmoothAffineOriginAndOneActualReturnNormalizeTheReachedOrdinaryHalfSheetToOneRealStationaryClockWithAnExplicitSmoothInverseR3
import C30RSeatEndsEnteredPhysicalExponential
import C30RSeatEndsEquivariantMaterialGeometry
import C30RSeatEndsSignedMaterialDirection
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On the ORIGINAL R20 finite band, including orbits with no material
bifurcation origin, the full positive affine half is physically swept.
Its gauge-normalized logarithm translates exactly by every true stationary
time. The original cut is read back at its explicitly measured smooth
height and every clock line has the original affinely propagated null
tangent, with its strictly positive derivative. -/
theorem the_actual_R20_ordinary_band_of_a_mixed_component_with_its_real_return_is_an_entire_smooth_stationary_logarithmic_half_horizon_in_the_original_spacetime
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)(inv:∀s x,x∈C→F s x∈C)
    (side:∀x∈C,x.val.point∈(if up then H.Hplus else H.Hminus))
    (T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈C,F T x=x)
    (orig:∀x:C,ActualCommonPeriodPhysicalHalfRay H up (k x.val).2 T a (Real.log a/T)):
    let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I;let Q:=if up then H else H.horizonTimeReverse
    let κ:=Real.log a/T;let time:=orientedStationaryTime up
    let P:=fun (s:ℝ)(x:C)=>(⟨F (time s) x.val,inv _ _ x.property⟩:C)
    ∃ch:ChartedSpace (ℝ×ℝ) C,letI:=ch
    ∃man:IsManifold I ∞ C,letI:=man
    ∃W:(p:M)→TVec p,let q:=fun x:C=>x.val.val.point
    let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
    ∃(B:ℝ→C→ℝ×ℝ)(w:C→ℝ),let A:=fun x:C=>(B T x).1/(a-1)
    let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
    let V:=fun v:ℝ×C=>(H.originalCenteredAffinePhase (L v.2) (K v)).1
    let h:=fun x:C=>(Real.log (A x)+w x)/κ
    (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
      (∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (time s) (L x)) (B s x)) ∧
      ContMDiff Z I ∞ (fun z:ℝ×C=>P z.1 z.2) ∧ (∀x,P T x=x ∧ (B T x).2=a⁻¹) ∧
      (∀x,0<A x) ∧ ActuallyNormalizedPositiveAffineClock P B A w κ ∧
      ContMDiff I STModel ∞ q ∧ (∀x:C,∀v:ℝ×ℝ,v≠0→0<H.actualOrdinarySectionForm q x v v) ∧
      ContMDiff I RModel ∞ h ∧ (∀x,V (h x,x)=q x) ∧
      ContMDiff Z STModel ∞ V ∧ (∀v,Injective (mfderiv Z STModel V v)) ∧
      (∀v,V v∈Q.Hplus) ∧ (∀s v,V (v.1+s,P s v.2)=H.flow.eval (time s) (V v)) ∧
      (∀t y,let v:ℝ×C:=(t,y);let u:=κ*Real.exp (κ*t-w y)
         let tangent:=mfderiv Z STModel V v (1,0)
         0<u ∧ tangent=u • (H.originalCenteredAffinePhase (L y) (K v)).2 ∧
           Q.g (V v) tangent tangent=0 ∧ Q.g (V v) tangent (Q.timeDirection (V v))<0):=by
  classical
  intro I Z Q κ time P
  obtain ⟨ch,m,W,future,ws,B,chart,qs,positive,seeds,ps,bs,read,law,As,ap,_,ret⟩:=
    the_physical_affine_cut_level_above_its_fixed_point_and_its_logarithmic_time_are_smooth_positive_native_angular_data_of_the_same_original_period_return R dyn up C oc inv side T a tp gt fix orig
  letI native:ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI smooth:IsManifold I ∞ ↥C:=m
  let q:=fun x:C=>x.val.val.point
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  let A:=fun x:C=>(B T x).1/(a-1)
  let d:=fun (s:ℝ)(x:C)=>B s (P (-s) x)
  let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
  let J:=fun v:ℝ×C=>(H.originalCenteredAffinePhase (L v.2) v.1).1
  have pz(y:C):P 0 y=y:=by
    have t0:time 0=0:=by cases up <;> simp [time,orientedStationaryTime]
    exact Subtype.ext ((congrArg (fun t=>F t y.val) t0).trans (dyn.zero y.val))
  have pg(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=by
    have add:time (s+t)=time s+time t:=by cases up <;> simp [time,orientedStationaryTime,add_comm]
    exact Subtype.ext ((congrArg (fun s=>F s y.val) add).trans (dyn.add _ _ _))
  have sp(s:ℝ)(y:C):0<(B s y).2:=(read s y).2.1
  obtain ⟨w,cl⟩:=the_actual_positive_affine_normal_cocycle_has_an_explicit_smooth_stationary_time_and_reciprocal_radius_on_its_whole_genuinely_reached_half_for_every_real_time
    P B pz pg ps.continuous bs sp law T a tp gt A As ap (fun x=>(ret x).1) (fun x=>(ret x).2.1) (fun x=>(ret x).2.2)
  have fullClock : ActuallyNormalizedPositiveAffineClock P B A w κ := cl
  obtain ⟨wr,_,oΩ,ks,us,zK,back,ds,shift,atOld⟩:=cl
  let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
  let V:=fun v:ℝ×C=>J (K v,v.2)
  let U₁:=fun v:ℝ×C=>(Real.log (v.1+A v.2)+w v.2)/κ
  let inj:=fun v:ℝ×C=>(K v,v.2)
  let G₁:=fun v:ℝ×C=>(U₁ v,v.2)
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have original(y:C):q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (k y.val).2.2:=by
    have h:=(dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (side _ y.property)).self_of_nhds
    exact ⟨h.2.1,h.2.2⟩
  have oriented(y:C):Q.g (q y) (L y).2 (L y).2=0 ∧ Q.g (q y) (L y).2 (Q.timeDirection (q y))<0:=by
    let v:SpaceTimeModel:=(k y.val).2.2
    have h:=original y
    have mk:Q.trueOrientedOrdinaryHorizonVelocity (q y) v:=h.2
    obtain ⟨c,cp,sc⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) h.1 v v (W (q y)) mk (Or.inl mk) (future y.val)).1
    let g:ChartBilinear:=Q.g (q y);let T₀:SpaceTimeModel:=Q.timeDirection (q y)
    have nv:g v v=0:=mk.1
    have neg:g v T₀<0:=mk.2.1
    change g (horizonObserverNormalize g v (W (q y))) (horizonObserverNormalize g v (W (q y)))=0 ∧ g (horizonObserverNormalize g v (W (q y))) T₀<0
    rw [sc]
    change g (c • v) (c • v)=0 ∧ g (c • v) T₀<0
    simp only [map_smul,smul_apply,smul_eq_mul,nv,mul_zero,true_and]
    exact mul_neg_of_pos_of_neg cp neg
  have fields(y:C):H.g (q y) (L y).2 (L y).2=0 ∧ (L y).2≠0:=by
    refine ⟨gQ ▸ (oriented y).1,?_⟩
    intro eq
    let g:ChartBilinear:=Q.g (q y)
    let t:SpaceTimeModel:=Q.timeDirection (q y)
    have zero:g (0:SpaceTimeModel) t=0:=by simp
    have h:g (L y).2 t<0:=(oriented y).2
    exact (ne_of_lt h) ((congrArg (fun v:SpaceTimeModel=>g v t) eq).trans zero)
  have bz:=the_real_cocycle_of_positive_affine_readings_has_identity_value_at_zero P B pz sp law
  have geom:=the_original_positive_affine_reads_and_initial_physical_null_jet_turn_the_entire_reached_stationary_sheet_into_a_true_smooth_spacetime_immersion H up P B L pz pg ps bs bz law read qs positive fields seeds oΩ
  have fut:=the_true_material_velocity_on_the_whole_attained_affine_clock_domain_is_future_null_for_the_correct_original_horizon_orientation H up P B L pz pg read oriented
  have event:=the_attained_affine_parameter_in_the_original_stationary_cocycle_always_gives_an_event_on_the_same_actual_visible_horizon H up P B L K pz pg read (fun x=>(original x).1) (fun v=>(zK v).1)
  have ins:ContMDiff Z Z ∞ inj:=ks.prodMk contMDiff_snd
  have left:G₁∘inj=id:=funext (fun x=>Prod.ext (zK x).2 rfl)
  have vs:ContMDiff Z STModel ∞ V:=by
    intro v
    have j₁:ContMDiffAt Z STModel ∞ J (inj v):=(geom.1 _ (zK v).1).1
    change ContMDiffAt Z STModel ∞ (J ∘ inj) v
    exact j₁.comp v (ins v)
  have injd(v:ℝ×C):Injective (mfderiv Z Z inj v):=by
    have ds:ContMDiffAt Z Z ∞ G₁ (inj v):=(us _ (zK v).1).prodMk contMDiffAt_snd
    have eq:mfderiv Z Z (G₁∘inj) v=mfderiv Z Z id v:=by rw [left]
    rw [mfderiv_comp v (ds.mdifferentiableAt (by decide)) (ins.mdifferentiable (by decide) v),mfderiv_id] at eq
    intro u v₀ uv
    have undo(z:TangentSpace Z v):mfderiv Z Z G₁ (inj v) (mfderiv Z Z inj v z)=z:=DFunLike.congr_fun eq z
    exact (undo u).symm.trans ((congrArg (mfderiv Z Z G₁ (inj v)) uv).trans (undo v₀))
  have dj(v:ℝ×C):mfderiv Z STModel V v=(mfderiv Z STModel J (inj v)).comp (mfderiv Z Z inj v):=
    mfderiv_comp v ((geom.1 _ (zK v).1).1.mdifferentiableAt (by decide)) (ins.mdifferentiable (by decide) v)
  have kp:0<κ:=div_pos (Real.log_pos gt) tp
  refine ⟨ch,m,W,B,w,future,read,ps,fun x=>⟨(ret x).1,(ret x).2.1⟩,ap,fullClock,qs,positive,?_,?_,vs,?_,event,?_,?_⟩
  · intro y
    exact (((contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr (ap y).ne')).comp y (As y)).add (wr y)).div₀ contMDiffAt_const kp.ne'
  · intro y
    change (H.originalCenteredAffinePhase (L y) (K ((Real.log (A y)+w y)/κ,y))).1=q y
    have own:K ((Real.log (A y)+w y)/κ,y)=0:=atOld y
    rw [own];exact congrArg Prod.fst (true_zero_read H (L y)).2
  · intro v;rw [dj];exact (geom.1 _ (zK v).1).2.comp (injd v)
  · intro s v
    have back:P (-s) (P s v.2)=v.2:=by rw [←pg,neg_add_cancel,pz]
    have move:G s (inj v)=inj (v.1+s,P s v.2):=by
      refine Prod.ext ?_ ?_
      · change readLift (B s (P (-s) (P s v.2))) (K v)=K (v.1+s,P s v.2)
        rw [back]
        exact (shift s v.1 v.2).symm
      · rfl
    calc
      V (v.1+s,P s v.2)=J (G s (inj v)):=congrArg J move.symm
      _=_:=(geom.2 s _ (zK v).1).2
  · intro t y v u tangent
    have old:=fut (inj v) (zK v).1
    let arc:=fun t:ℝ=>H.originalCenteredAffinePhase (L y) t
    let base:ℝ→M:=Prod.fst∘arc
    have jet:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)).2.2.2.2 (K v) old.1
    let e:=fun t:ℝ=>(t,y);let f:=fun t:ℝ=>K (t,y)
    have ein:MDifferentiableAt RModel Z e t:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have de:mfderiv RModel Z e t (1:ℝ)=(1,0):=by
      change mfderiv RModel Z (fun t:ℝ=>(id t,(fun _:ℝ=>y) t)) t (1:ℝ)=_
      rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const];rfl
    have df:HasDerivAt f u t:=(ds t y).1
    have col:=mfderiv_comp_apply t jet.physical_jet.1 (mdifferentiableAt_iff_differentiableAt.mpr df.differentiableAt) (1:ℝ)
    change velocity (base∘f) t=mfderiv RModel STModel base (K v) (mfderiv RModel RModel f t (1:ℝ)) at col
    have ur:mfderiv RModel RModel f t (1:ℝ)=u:=by rw [mfderiv_eq_fderiv];change deriv f t=u;exact df.deriv
    have ms:mfderiv RModel STModel base (K v) u=u • velocity base (K v):=by
      let D:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel base (K v)
      change D u=u • D (1:ℝ);rw [←D.map_smul];simp
    have h:=mfderiv_comp_apply t (vs.mdifferentiable (by decide) v) ein (1:ℝ)
    change velocity (base∘f) t=mfderiv Z STModel V v (mfderiv RModel Z e t (1:ℝ)) at h
    rw [de] at h
    have vel:tangent=u • (arc (K v)).2:=h.symm.trans (col.trans ((congrArg (mfderiv RModel STModel base (K v)) ur).trans (ms.trans (congrArg (fun v:SpaceTimeModel=>u • v) jet.physical_jet.2))))
    have upos:0<u:=(ds t y).2
    have null:Q.g (V v) (arc (K v)).2 (arc (K v)).2=0:=old.2.1
    have sig:Q.g (V v) (arc (K v)).2 (Q.timeDirection (V v))<0:=old.2.2
    let g:ChartBilinear:=Q.g (V v)
    let a₀:SpaceTimeModel:=(arc (K v)).2
    let t₀:SpaceTimeModel:=Q.timeDirection (V v)
    have z₀:g a₀ a₀=0:=null
    have neg₀:g a₀ t₀<0:=sig
    have z₁:g (u • a₀) (u • a₀)=0:=by simp only [map_smul,smul_apply,smul_eq_mul,z₀,mul_zero]
    have neg₁:g (u • a₀) t₀<0:=by
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg upos neg₀
    refine ⟨upos,vel,?_,?_⟩
    · change g tangent tangent=0
      rw [vel];exact z₁
    · change g tangent t₀<0
      rw [vel];exact neg₁

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_R20_ordinary_band_of_a_mixed_component_with_its_real_return_is_an_entire_smooth_stationary_logarithmic_half_horizon_in_the_original_spacetime
