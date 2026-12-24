import C30RSeatEndsEveryCountedOrdinaryPhysicalComponentHasItsOwnPeriodicNormalizedSignedGaussianCollarWithTheOriginalExteriorSideFullTimeMetricAndMaxwellFieldsAndTheExactGravitySlopeR3
import C30RSeatEndsTheActualNormalizedPeriodicOrdinaryGeneratorIncludingTheZeroKappaCasePaysTheFullEinsteinMaxwellRadialRecurrenceAndAllItsTrueMetricAndFaradayJetsAtEveryAngle
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


def ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ δ:ℝ)(O:Set (ℝ×ℝ)):Prop:=
    let K:=actualSingleNullCollarRead;let Y:=X∘K
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
    let W:=K ⁻¹' (Ioo (-δ) δ×ˢ ((univ:Set ℝ)×ˢO))
    let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
    let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
    let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
    let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
    let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
    let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
    let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
    (∀z∈W,axisRead 1 z=0→∀i:Ix4,gncScreenSlot i→
      chartPartial (fun u=>christoffel G u 0 i 0) z 0-chartPartial (fun u=>christoffel G u 0 0 0) z i=0) ∧
      ∀n:ℕ,GNCActualJointOriginalFlat W n f₁ h₂ h₃ p q s Z

theorem the_original_counted_ordinary_clock_pays_the_normalized_physical_electrovac_data_and_all_orders_on_its_same_signed_generator_at_every_actual_angle
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) (period:ℝ)(pp:0<period)(fix:∀x∈c.val,F period x=x):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(κ:ℝ)(T₀:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (Λ r w)
      (∀y:C,let e:=chartAt (ℝ×ℝ) y;let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
        ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃d>0,
          OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ period (orientedStationaryTime up period) d O ∧
          ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X κ d O ∧
          ∀r∈Ioo (0:ℝ) d,∀z∈O,∀t:ℝ,X (r,t,z)∈H.outside) ∧
      IsManifold I ∞ C ∧ (∀s (y:C),(P.eval s y).val=F (orientedStationaryTime up s) y.val) ∧
      (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧ (∀w,V w∈Q.Hplus) ∧ ContMDiff I RModel ∞ T₀ ∧ (∃B:ℝ,∀y,|T₀ y|≤B) ∧
      (∀y,V (T₀ y,y)=q y) ∧ ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
      ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y a,a≠0→0<H.actualOrdinarySectionForm q y a a) ∧
      (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0) ∧
      (∀w,Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0) ∧
      (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2))) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
      (∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
        (∀r w,(j r w).val=J r.val w) ∧
        (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (orientedStationaryTime up t) (j r w).val) ∧
        let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
        ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2)) ∧
      ∃δ>0,∀r∈Ioo (-δ) δ,∀w:ℝ×C,Q.Flight 1 (Λ r w) (Q.actualExpPhase (Λ r w)) ∧
        (∀s,J r (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)) ∧
        velocity (fun s:ℝ=>J r (w.1+s,P.eval s w.2)) 0=Q.T (J r w) ∧
        ∀s,∀a b:TVec (J r w),
          let L:=mfderiv STModel STModel (Q.flow.eval s) (J r w)
          Q.g (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.g (J r w) a b ∧
          Q.F (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.F (J r w) a b:=by
  classical
  intro C Q q
  obtain ⟨ch,P,κ,u,V,N,man,account,rooms,horizon,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,half,flights⟩:=
    the_original_counted_ordinary_component_has_one_normalized_signed_Gaussian_tube_at_its_own_constant_surface_gravity_with_the_true_DOC_side_and_both_original_fields_at_every_time R dyn c up ord period pp fix
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
  have zeroJ(w:ℝ×C):J 0 w=V w:=by
    change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
    rw [zero_smul]
    exact congrArg (fun q:M×SpaceTimeModel=>q.1) (Q.actualExpPhase_zero_launch (V w))
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have fQ:Q.F=H.F:=by cases up <;> rfl
  have angular(y:C):P.eval period y=y:=by
    apply Subtype.ext
    rw [account]
    cases up
    · change F (-period) y.val=y.val
      calc
        F (-period) y.val=F (-period) (F period y.val):=congrArg (F (-period)) (fix y.val y.property).symm
        _=F (-period+period) y.val:=(dyn.add _ _ _).symm
        _=y.val:=by rw [neg_add_cancel,dyn.zero]
    · exact fix y.val y.property
  have ret:∀K:Set C,IsCompact K→∃δ>0,∀r∈Ioo (-δ) δ,∀t:ℝ,∀y∈K,J r (t+period,y)=H.flow.eval (orientedStationaryTime up period) (J r (t,y)):=by
    intro K kc
    obtain ⟨δ,dp,all⟩:=flights
    refine ⟨δ,dp,?_⟩
    intro r hr t y hy
    have eq: J r (t+period,P.eval period y)=H.flow.eval (orientedStationaryTime up period) (J r (t,y)):=(all r hr (t,y)).2.1 period
    rwa [angular] at eq
  have posSide:∃δ>0,∀r∈Ioo (0:ℝ) δ,∀w,J r w∈H.outside:=by
    obtain ⟨δ,dp,j,read,_,_⟩:=half
    refine ⟨δ,dp,?_⟩
    intro r hr w
    have eq:(j ⟨r,hr⟩ w).val=J r w:=read ⟨r,hr⟩ w
    exact eq ▸ (j ⟨r,hr⟩ w).property
  refine ⟨ch,P,κ,u,V,N,?_,man,account,rooms,horizon,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,half,flights⟩
  have inRooms:=the_signed_Gaussian_exponential_of_one_actual_constant_gravity_clock_on_the_ordinary_horizon_pays_its_own_periodic_electrovac_source_and_full_radial_recurrence_also_when_kappa_is_zero H Q gQ fQ V J q κ period (orientedStationaryTime up period) pp zeroJ vs horizon rooms (by rw [←gQ];exact metric) ret posSide
  intro y e X
  obtain ⟨O,op,oy,sub,δ,dp,em,enter⟩:=inRooms y
  refine ⟨O,op,oy,sub,δ,dp,em,?_,enter⟩
  exact every_original_periodic_missing_arm_pays_its_own_normal_curl_and_every_joint_radial_order_on_its_actual_signed_source H X κ period (orientedStationaryTime up period) δ O em
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_counted_ordinary_clock_pays_the_normalized_physical_electrovac_data_and_all_orders_on_its_same_signed_generator_at_every_actual_angle
