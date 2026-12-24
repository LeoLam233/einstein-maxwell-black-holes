import C30RSeatEndsTheSameOriginalGaussianExponentialOfTheLogarithmicallyReachedPhysicalHorizonHasItsOwnNonsingularSignedRoomAndTheExactConstantSurfaceGravityRowR3
import C30RSeatEndsEveryOriginalPeriodicMixedOrdinaryBandIsItsActualSmoothImmersedHalfHorizonWithOneAllTimeStationaryLogarithmicClockAndTheTrueOldCutR6
import C30RSeatEndsTheOneActualMarkedSpacelikeCutOfAnOriginalOrdinaryHalfGivesTheEntirePullbackMetricOfEverySmoothCompleteNullClockAndItsOwnEquivariantTransverseNormalR2
import C30RSeatEndsTheActualPeriodicAngularActionGivesEachPointOfANoncompactMixedOrdinaryBandACofinalCompactInvariantNeighborhoodAndOnePhysicalTransverseWidthAtAllTimesR2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def actualFullGaussianNormalOfTheOriginalPeriodicMixedArm
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→F s y∈C)
    (T a:ℝ):Prop:=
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
    let h:=fun x:C=>(Real.log (A x)+w x)/κ;let D:=fun (v:ℝ×C)=>mfderiv Z STModel V v
    ContMDiff Z I ∞ (fun u:ℝ×C=>P u.1 u.2) ∧
      ((∀v,K v∈H.originalCenteredAffineDomain (L v.2)) ∧
       (∀y:C,∃u:ℝ,0<u ∧ L y=phaseScale u (k y.val).2) ∧
       (∀y:C,P T y=y ∧ (B T y).2=a⁻¹) ∧
       (∀y:C,∀l:ℝ×ℝ,l≠0→0<H.actualOrdinarySectionForm q y l l)) ∧
    (∀s y,ActualAffineRead H (L (P s y)) (H.stationaryPhase (time s) (L y)) (B s y)) ∧
      ActuallyNormalizedPositiveAffineClock P B A w κ ∧ ContMDiff I RModel ∞ h ∧
      (∀y,V (h y,y)=q y) ∧ ContMDiff Z STModel ∞ V ∧ (∀v,V v∈Q.Hplus) ∧
      (∀(v:ℝ×C)(l r:ℝ×(ℝ×ℝ)),Q.g (V v) (D v l) (D v r)=H.actualOrdinarySectionForm q v.2 l.2 r.2) ∧
      ∃N:(v:ℝ×C)→TVec (V v),let Λ:=fun (r:ℝ)(v:ℝ×C)=>(V v,r • N v)
        let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (Λ r v)
        (∀v,Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀l:ℝ×ℝ,Q.g (V v) (D v (0,l)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0) ∧
        (∀s v,H.stationaryPhase (time s) (V v,N v)=(V (v.1+s,P s v.2),N (v.1+s,P s v.2))) ∧
        (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧
        (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
        ∀A₀:Set C,IsCompact A₀→∃K₀:Set C,IsCompact K₀ ∧ A₀⊆K₀ ∧ (∀s y,y∈K₀→P s y∈K₀) ∧ ∃ε>0,
          (∀r∈Ioo (-ε) ε,∀v:ℝ×C,v.2∈K₀→Q.Flight 1 (Λ r v) (Q.actualExpPhase (Λ r v)) ∧
             ∀s,J r (v.1+s,P s v.2)=H.flow.eval (time s) (J r v)) ∧
          ∀r∈Ioo (0:ℝ) ε,∀v:ℝ×C,v.2∈K₀→∃(E E₀:H.actualOutsideOpen),
              E.val=J r v ∧ E₀.val=J r (0,P (-v.1) v.2) ∧ H.actualOrbitProjection E=H.actualOrbitProjection E₀

/-- The g-normal, the exponential and the two events used in the orbit
identification are all from the original spacetime. A compact carrier is
invariant for the full angular action even if the ordinary piece is not
itself compact. The reduction to zero time does not invert the angular
map of an arbitrarily chosen recut of S1. -/
theorem on_the_same_periodic_ordinary_band_of_the_actual_mixed_component_the_complete_logarithmic_Gaussian_tube_has_its_own_genuine_constant_surface_gravity_and_true_zero_time_orbit_reference
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)(inv:∀s y,y∈C→F s y∈C)
    (side:∀y∈C,y.val.point∈(if up then H.Hplus else H.Hminus))
    (T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈C,F T x=x)
    (origin:∀x:C,ActualCommonPeriodPhysicalHalfRay H up (k x.val).2 T a (Real.log a/T)):
    actualFullGaussianNormalOfTheOriginalPeriodicMixedArm R (F:=F) k up C inv T a:=by
  classical
  unfold actualFullGaussianNormalOfTheOriginalPeriodicMixedArm
  intro I Z Q κ time P
  obtain ⟨ch,m,W,B,w,future,actual,ps,period,_,clock,qs,pos,hs,old,vs,rank,horizon,action,speed⟩:=
    the_actual_R20_ordinary_band_of_a_mixed_component_with_its_real_return_is_an_entire_smooth_stationary_logarithmic_half_horizon_in_the_original_spacetime R dyn up C oc inv side T a tp gt fix origin
  letI natChart:ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI natSmooth:IsManifold I ∞ ↥C:=m
  let q:=fun x:C=>x.val.val.point
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  let A:=fun x:C=>(B T x).1/(a-1)
  let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
  let V:=fun v:ℝ×C=>(H.originalCenteredAffinePhase (L v.2) (K v)).1
  let D:=fun v=>mfderiv Z STModel V v
  let h:=fun x:C=>(Real.log (A x)+w x)/κ
  let γ:=H.actualOrdinarySectionForm q
  have oq:Q.outside=H.outside:=by cases up;exact H.horizonTimeReverse_outside;rfl
  have gq:Q.g=H.g:=by cases up <;> rfl
  have eqform(y:C)(u v:ℝ×ℝ):Q.actualOrdinarySectionForm q y u v=γ y u v:=by
    change Q.g (q y) _ _=H.g (q y) _ _
    rw [gq]
  have pz(y:C):P 0 y=y:=by
    have t0:time 0=0:=by cases up <;> simp [time,orientedStationaryTime]
    exact Subtype.ext ((congrArg (fun s=>F s y.val) t0).trans (dyn.zero y.val))
  have pg(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=by
    have add:time (s+t)=time s+time t:=by cases up <;> simp [time,orientedStationaryTime,add_comm]
    exact Subtype.ext ((congrArg (fun s=>F s y.val) add).trans (dyn.add _ _ _))
  let P₀:StationaryFlow ↥C:=⟨P,pz,pg⟩
  have eqF(s:ℝ):Q.flow.eval s=H.flow.eval (time s):=by cases up <;> rfl
  have eqP(s:ℝ)(x:M×SpaceTimeModel):Q.stationaryPhase s x=H.stationaryPhase (time s) x:=by cases up <;> rfl
  have af(s:ℝ)(v:ℝ×C):V (v.1+s,P s v.2)=Q.flow.eval s (V v):=(action s v).trans (congrFun (eqF s) (V v)).symm
  have nq(v:ℝ×C):Q.g (V v) (D v (1,0)) (D v (1,0))=0 ∧ Q.g (V v) (D v (1,0)) (Q.timeDirection (V v))<0:=by
    obtain ⟨_,_,n,f⟩:=speed v.1 v.2;exact ⟨n,f⟩
  have qpos(y:C)(u:ℝ×ℝ)(nu:u≠0):0<Q.actualOrdinarySectionForm q y u u:=by rw [eqform];exact pos y u nu
  obtain ⟨metric,N,normal,nequiv⟩:=a_smooth_reached_ordinary_clock_sheet_in_the_true_horizon_with_its_original_cut_owns_all_its_original_metric_rows_and_one_unique_outward_transverse_null_on_every_time_level
    Q q h V P hs qs old horizon pz pg (fun s=>ps.comp (contMDiff_const.prodMk contMDiff_id)) vs af qpos nq
  have gram(v:ℝ×C)(l r:ℝ×(ℝ×ℝ)):Q.g (V v) (D v l) (D v r)=γ v.2 l.2 r.2:=(metric v l r).trans (eqform v.2 _ _)
  have n(v:ℝ×C):Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀l:ℝ×ℝ,Q.g (V v) (D v (0,l)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0:=
    ⟨(normal v).1,(normal v).2.1,(normal v).2.2.1⟩
  let Λ:=fun (r:ℝ)(v:ℝ×C)=>(V v,r • N v)
  let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (Λ r v)
  obtain ⟨sgn,wide⟩:=each_actual_periodic_ordinary_label_has_a_compact_invariant_angular_neighborhood_and_one_uniform_signed_radius_for_the_original_flights_and_the_true_DOC_reference_at_every_real_time
    Q P₀ V γ N T tp ps.continuous (fun y=>(period y).1) vs rank gram pos (fun v=>(nq v).2) n (fun v=>(normal v).2.2.2.1) horizon nequiv
  have dom(v:ℝ×C):K v∈H.originalCenteredAffineDomain (L v.2):=by
    have attained:=((clock.2.2.2.2.2.1 v).1)
    obtain ⟨s,off⟩:=attained
    change (B s (P (-s) v.2)).1=K v at off
    have back:P s (P (-s) v.2)=v.2:=by rw [←pg,add_neg_cancel,pz]
    have entry:=(actual s (P (-s) v.2)).1
    change (B s (P (-s) v.2)).1 ∈ H.originalCenteredAffineDomain (L (P s (P (-s) v.2))) at entry
    rw [back,off] at entry;exact entry
  have gauge(y:C):∃u:ℝ,0<u ∧ L y=phaseScale u (k y.val).2:=by
    have mark:=(dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (side _ y.property)).self_of_nhds
    have hv:Q.trueOrientedOrdinaryHorizonVelocity (q y) (k y.val).2.2:=mark.2.2
    obtain ⟨u,rp,col⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) mark.2.1 _ _ (W (q y)) hv (Or.inl hv) (future y.val)).1
    exact ⟨u,rp,Prod.ext (dyn.mark y.val).1.symm col⟩
  refine ⟨ch,m,W,B,w,ps,⟨dom,gauge,period,pos⟩,actual,clock,hs,old,vs,horizon,gram,N,n,fun s v=>(eqP s (V v,N v)).symm.trans (nequiv s v),?_,?_,?_⟩
  · intro t y
    exact every_actual_signed_exponential_room_of_the_physical_logarithmic_half_has_full_spacetime_inverse_and_its_own_radial_longitudinal_metric_slope H Q gq V γ N L κ w A (fun _=>rfl) dom vs rank gram pos (fun v=>(nq v).2) n t y
  · intro t y;simpa only [←oq] using sgn t y
  · intro A₀ ac
    obtain ⟨D₀,dc,cover,stable,ε,ep,flight,exterior⟩:=wide A₀ ac
    refine ⟨D₀,dc,cover,stable,ε,ep,?_,?_⟩
    · intro r hr v hv
      have fr:=flight r hr v hv
      exact ⟨fr.1,fun s=>(fr.2 s).trans (congrFun (eqF s) _)⟩
    · intro r hr v hv
      let y₀:=P (-v.1) v.2
      have mem:y₀∈D₀:=stable _ _ hv
      let E:H.actualOutsideOpen:=⟨J r v,by change J r v∈H.outside; rw [←oq]; exact exterior r hr v hv⟩
      let E₀:H.actualOutsideOpen:=⟨J r (0,y₀),by change J r (0,y₀)∈H.outside; rw [←oq]; exact exterior r hr (0,y₀) mem⟩
      have f:=(flight r ⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩ ((0:ℝ),y₀) mem).2 v.1
      have back:P v.1 y₀=v.2:=by change P v.1 (P (-v.1) v.2)=v.2;rw [←pg,add_neg_cancel,pz]
      change J r (0+v.1,P v.1 y₀)=Q.flow.eval v.1 (J r (0,y₀)) at f
      rw [zero_add,back,eqF] at f
      refine ⟨E,E₀,rfl,rfl,?_⟩
      symm
      apply Quotient.sound
      exact ⟨time v.1,f.symm⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_the_same_periodic_ordinary_band_of_the_actual_mixed_component_the_complete_logarithmic_Gaussian_tube_has_its_own_genuine_constant_surface_gravity_and_true_zero_time_orbit_reference
