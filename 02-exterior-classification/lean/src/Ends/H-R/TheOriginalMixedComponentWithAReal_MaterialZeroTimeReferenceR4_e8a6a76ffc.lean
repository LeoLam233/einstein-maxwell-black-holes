import C30RSeatEndsTheSamePeriodicOrdinaryArmOfTheOriginalMixedFiniteEdgeSuppliesTheTrueAllClockGNCJetAndReferenceForEveryGenuineAngularRoomR6
import C30RSeatEndsOneEntireRealStationaryPeriodOfActualSmoothSignedFourDimensionalRoomsOpensOneGeometricTubeForEveryTimeAndKeepsEveryOriginalMetricAndMaxwellRowR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def OriginalMixedArmOwnsItsActualGaussianHalf {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s x,x∈C→F s x∈C)(T a:ℝ):Prop:=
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
        (∀A₀:Set C,IsCompact A₀→∃K₀:Set C,IsCompact K₀ ∧ A₀⊆K₀ ∧ (∀s y,y∈K₀→P s y∈K₀) ∧ ∃ε>0,
          (∀r∈Ioo (-ε) ε,∀v:ℝ×C,v.2∈K₀→Q.Flight 1 (Λ r v) (Q.actualExpPhase (Λ r v)) ∧
             ∀s,J r (v.1+s,P s v.2)=H.flow.eval (time s) (J r v)) ∧
          ∀r∈Ioo (0:ℝ) ε,∀v:ℝ×C,v.2∈K₀→∃E E₀:H.actualOutsideOpen,
              E.val=J r v ∧ E₀.val=J r (0,P (-v.1) v.2) ∧ H.actualOrbitProjection E=H.actualOrbitProjection E₀) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ))
          let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
          ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃η>0,
            (∀r∈Ioo (-η) η,∀b∈O,∀t:ℝ,
              PhysicalRegularAt X (r,t,b) ∧ X (r,t+T,b)=H.flow.eval (time T) (X (r,t,b)) ∧
              ∀u v:E,PhysicalPullbackAt H.g X (r,t+T,b) u v=PhysicalPullbackAt H.g X (r,t,b) u v ∧
                       PhysicalPullbackAt H.F X (r,t+T,b) u v=PhysicalPullbackAt H.F X (r,t,b) u v) ∧
            ∀r∈Ioo (0:ℝ) η,∀b∈O,∀t:ℝ,X (r,t,b)∈H.outside

/-- The g-normal, the exponential and the two events used in the orbit
identification are all from the original spacetime. A compact carrier is
invariant for the full angular action even if the ordinary piece is not
itself compact. The reduction to zero time does not invert the angular
map of an arbitrarily chosen recut of S1. -/
theorem the_original_mixed_periodic_half_supplies_one_open_four_dimensional_source_for_all_real_logarithmic_times_with_the_genuine_original_g_and_F_periodic_and_the_actual_zero_time_reference_unchanged
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(oc:IsOpen C)(inv:∀s y,y∈C→F s y∈C)
    (side:∀y∈C,y.val.point∈(if up then H.Hplus else H.Hminus))
    (T a:ℝ)(tp:0<T)(gt:1<a)(fix:∀x∈C,F T x=x)
    (origin:∀x:C,ActualCommonPeriodPhysicalHalfRay H up (k x.val).2 T a (Real.log a/T)):
    OriginalMixedArmOwnsItsActualGaussianHalf R F k up C inv T a:=by
  classical
  unfold OriginalMixedArmOwnsItsActualGaussianHalf
  intro I Z Q κ time P
  obtain ⟨ch,m,W,B,w,ps,geometry,actual,clock,hs,old,vs,honest,metric,N,normal,eq,room,sgn,tube⟩:=
    on_the_same_periodic_ordinary_band_of_the_actual_mixed_component_the_complete_logarithmic_Gaussian_tube_has_its_own_genuine_constant_surface_gravity_and_true_zero_time_orbit_reference R dyn up C oc inv side T a tp gt fix origin
  letI natChart:ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI natSmooth:IsManifold I ∞ ↥C:=m
  let q:=fun x:C=>x.val.val.point
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  let A:=fun x:C=>(B T x).1/(a-1)
  let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
  let V:=fun v:ℝ×C=>(H.originalCenteredAffinePhase (L v.2) (K v)).1
  let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
  have back(y:C):F (-T) y.val=y.val:=by
    calc
      F (-T) y.val=F (-T) (F T y.val):=congrArg (F (-T)) (fix y.val y.property).symm
      _=F (-T+T) y.val:=(dyn.add _ _ _).symm
      _=y.val:=by rw [neg_add_cancel,dyn.zero]
  have period(y:C):P T y=y:=by
    apply Subtype.ext
    cases up
    · exact back y
    · exact fix y.val y.property
  have ret:∀K₀:Set C,IsCompact K₀→∃ε>0,∀r∈Ioo (-ε) ε,∀t:ℝ,∀b∈K₀,J r (t+T,b)=H.flow.eval (time T) (J r (t,b)):=by
    intro K₀ kc
    obtain ⟨D₀,_,sub,_,ε,ep,all,_⟩:=tube K₀ kc
    refine ⟨ε,ep,?_⟩
    intro r hr t y hy
    have sh:=(all r hr (t,y) (sub hy)).2 T
    change J r (t+T,P T y)=H.flow.eval (time T) (J r (t,y)) at sh
    rwa [period] at sh
  refine ⟨ch,m,W,B,w,ps,geometry,actual,clock,hs,old,vs,honest,metric,N,normal,eq,room,sgn,tube,?_⟩
  have src:=the_signed_rooms_of_one_period_of_a_genuine_logarithmic_Gaussian_half_give_a_smaller_actual_four_dimensional_source_at_all_real_times_with_the_original_g_and_F_literally_periodic H V J κ T (time T) tp room ret
  intro y e E X
  obtain ⟨O,op,oy,ot,η,ηp,fields⟩:=src y
  letI : LocallyCompactSpace ↥C:=ChartedSpace.locallyCompactSpace (H:=ℝ×ℝ) ↥C
  obtain ⟨K₀,kc,ky⟩:=exists_compact_mem_nhds y
  obtain ⟨D₀,_,sub,_,ε,εp,_,exterior⟩:=tube K₀ kc
  let O' := O ∩ (e.target ∩ e.symm ⁻¹' interior K₀)
  have os:IsOpen O':=op.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior)
  have ey:y∈e.source:=mem_chart_source _ _
  have oy':e y∈O':=by
    refine ⟨oy,e.map_source ey,?_⟩
    change e.symm (e y)∈interior K₀
    rw [e.left_inv ey];exact mem_interior_iff_mem_nhds.mpr ky
  refine ⟨O',os,oy',fun _ hb=>ot hb.1,min η ε,lt_min ηp εp,?_,?_⟩
  · intro r hr b hb t
    exact fields r ⟨(neg_le_neg (min_le_left η ε)).trans_lt hr.1,hr.2.trans_le (min_le_left η ε)⟩ b hb.1 t
  · intro r hr b hb t
    have inK:e.symm b∈K₀:=interior_subset hb.2.2
    obtain ⟨p,_,atp,_,_⟩:=exterior r ⟨hr.1,hr.2.trans_le (min_le_right η ε)⟩ (t,e.symm b) (sub inK)
    change J r (t,e.symm b)∈H.outside
    have pe:p.val=J r (t,e.symm b):=atp
    exact (congrArg (fun x:M=>x∈H.outside) pe).mp p.property
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_mixed_periodic_half_supplies_one_open_four_dimensional_source_for_all_real_logarithmic_times_with_the_genuine_original_g_and_F_periodic_and_the_actual_zero_time_reference_unchanged
