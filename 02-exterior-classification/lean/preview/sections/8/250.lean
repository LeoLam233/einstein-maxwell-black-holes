import C30RSeatEndsARealPeriodicHalfWhoseAffineOriginIsMissingHasOneNonsingularTwoAxisSmoothExtensionOfItsActualMetricAndFaradayFieldAgreesOnEveryPhysicalPositiveQuadrantR8
import C30RSeatEndsEveryOriginalNonmaterialPeriodicArmAlreadyPaysItsTrueSurfaceGravityNormalizedMetricBothPhysicalMaxwellEquationsAndTheFullVanishingSecondFundamentalFormR8
import C30RSeatEndsTheRealPositiveQuadrantMapsIntoTheSameFourDimensionalSpacetimeAsAnImmersionWithItsOwnExactPhysicalPositiveKillingPeriodR3
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The completed chart and the physical immersion with the genuine
reference orbit are made from the very same J. The map at the omitted
corner is not asserted to return an event of M. -/
def ActualMissingR20MaterialArmWithItsOwnTwoAxisFieldsAndDomain
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ):Prop:=
    let Q:=if up then H else H.horizonTimeReverse
    ∃ch:ChartedSpace (ℝ×ℝ) C,letI:=ch
    ∃man:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C,letI:=man
    ∃(W:(p:M)→TVec p)(B:ℝ→C→ℝ×ℝ)(w:C→ℝ),
      let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
      let κ:=Real.log a/T;let A:=fun y:C=>(B T y).1/(a-1)
      let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
      ∃N:(v:ℝ×C)→TVec (V v),let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
        (∀v,V v∈Q.Hplus) ∧ (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧
        ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞
          (fun u:ℝ×C=>(⟨P (orientedStationaryTime up u.1) u.2.val,inv _ _ u.2.property⟩:C)) ∧
        (let move:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
         let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
         let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I;let D:=fun v=>mfderiv Z STModel V v
         ((∀v,K v∈H.originalCenteredAffineDomain (L v.2)) ∧
          (∀y:C,∃u:ℝ,0<u ∧ L y=phaseScale u (k y.val).2) ∧
          (∀y:C,move T y=y ∧ (B T y).2=a⁻¹) ∧
          (∀y:C,∀l:ℝ×ℝ,l≠0→0<H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) y l l)) ∧
         (∀s y,ActualAffineRead H (L (move s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y)) ∧
         ContMDiff Z STModel ∞ V ∧
         (∀v l r,Q.g (V v) (D v l) (D v r)=H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) v.2 l.2 r.2) ∧
         (∀v,Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀l:ℝ×ℝ,Q.g (V v) (D v (0,l)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0) ∧
         ActuallyNormalizedPositiveAffineClock move B A w κ ∧
         ContMDiff I RModel ∞ (fun y:C=>(Real.log (A y)+w y)/κ) ∧
         (∀y:C,V ((Real.log (A y)+w y)/κ,y)=y.val.val.point) ∧
         (∀s v,H.stationaryPhase (orientedStationaryTime up s) (V v,N v)=
           (V (v.1+s,move s v.2),N (v.1+s,move s v.2)))) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let b:=e y
          let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
          let Y:=X∘actualSingleNullCollarRead;let I:=Y∘gncActualLogQuadrant κ
          let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
          ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃g F:Cov2,
            (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧
            (∀z∈U,(g z).det<0 ∧ g z 0 1=1/2 ∧ g z 1 1=0 ∧ g z 1 2=0 ∧ g z 1 3=0) ∧
            ActualRegisteredNormalFormOfTheCompletedArm κ T g U ∧
            (∀z∈U,z 0=0∨z 1=0→let x:=gncActualMeanSmoothQuadrantCore κ z
              g z 2 2=restMassActualNativeSpacetimeTensorPull Y H.g x 2 2 ∧
              g z 2 3=restMassActualNativeSpacetimeTensorPull Y H.g x 2 3 ∧
              g z 3 3=restMassActualNativeSpacetimeTensorPull Y H.g x 3 3) ∧
            ∀z∈U,0<z 0→0<z 1→
              PhysicalRegularAt I z ∧ I z∈H.outside ∧
              g z=restMassActualNativeSpacetimeTensorPull I H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull I H.F z ∧
              I (gncActualFourQuadrantBoost a z)=H.flow.eval (orientedStationaryTime up T) (I z) ∧
              (∀s:ℝ,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,⟨P (orientedStationaryTime up s) (e.symm (z 2,z 3)).val,inv _ _ (e.symm (z 2,z 3)).property⟩)
                =H.flow.eval (orientedStationaryTime up s) (I z)) ∧
              ∃(y₀:C)(E E₀:H.actualOutsideOpen),let v:=Real.log (axisRead 0 z)/κ
                y₀.val=P (orientedStationaryTime up (-v)) (e.symm (z 2,z 3)).val ∧
                E.val=I z ∧ E₀.val=J (κ*z 0*z 1/2) (0,y₀) ∧ H.actualOrbitProjection E=H.actualOrbitProjection E₀

theorem each_arm_with_a_missing_affine_origin_of_the_actual_signed_degree_section_has_a_smooth_metric_and_field_and_its_positive_quadrant_is_locally_isometrically_immersed_in_the_real_DOC_with_the_real_period
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {R:OriginalC30RSignedDegreeSection H}{P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{up:Bool}{C:Set (edgeOf R.sectionSet)}
    {inv:∀s y,y∈C→P s y∈C}{T a:ℝ}(tp:0<T)(gain:1<a)
    (arm:OriginalMixedArmOwnsItsActualGaussianHalf R P k up C inv T a):
    ActualMissingR20MaterialArmWithItsOwnTwoAxisFieldsAndDomain R P k up C inv T a:=by
  classical
  unfold ActualMissingR20MaterialArmWithItsOwnTwoAxisFieldsAndDomain
  intro Q
  let κ:=Real.log a/T
  have kp:0<κ:=div_pos (Real.log_pos gain) tp
  have a0:0<a:=lt_trans zero_lt_one gain
  have ak:Real.exp (κ*T)=a:=by rw [show κ*T=Real.log a by dsimp [κ];field_simp [tp.ne'],Real.exp_log a0]
  obtain ⟨ch,man,W,B,w,N,ord,rooms,ang,geometry,aff,read⟩:=
    the_same_actual_periodic_arm_at_a_missing_origin_itself_has_its_true_surface_gravity_and_Maxwell_pair_and_pays_the_full_null_second_form_before_applying_the_radial_induction tp arm
  letI natCh:ChartedSpace (ℝ×ℝ) C:=ch
  letI natMan:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
  refine ⟨ch,man,W,B,w,N,ord,rooms,ang,geometry,?_⟩
  intro y e b X Y I z₀
  obtain ⟨O,oo,oy,sub,δ,dp,em,interiorSide⟩:=read y
  obtain ⟨V,vz,g,F,sm,det,same,axis,normal,screen⟩:=
    the_genuine_signed_arm_produces_its_two_axis_completion_with_the_entire_actual_positive_domain_read_when_the_source_has_its_original_inward_side H X κ T (orientedStationaryTime up T) δ O kp tp dp oo b oy em
  obtain ⟨η,ep,ball⟩:=Metric.isOpen_iff.mp oo b oy
  let η₀:=η/2
  have e0:0<η₀:=half_pos ep
  have cube:Metric.closedBall b η₀⊆O:=fun x hx=>ball ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self ep))
  let K:=e.symm '' Metric.closedBall b η₀
  have comp:IsCompact K:=(isCompact_closedBall b η₀).image_of_continuousOn (e.continuousOn_symm.mono (cube.trans sub))
  obtain ⟨ε,sp,inside⟩:=aff K comp
  let r:=fun z:SpaceTimeModel=>κ*z 0*z 1/2
  let omega:=fun z:SpaceTimeModel=>(z 2,z 3)
  let v:=fun z:SpaceTimeModel=>Real.log (z 0)/κ
  let D:Set SpaceTimeModel:=V ∩ {z| |r z|<min ε δ} ∩ omega ⁻¹' Metric.ball b η₀
  have ro:Continuous r:=by dsimp [r];fun_prop
  have oc:Continuous omega:=by dsimp [omega];fun_prop
  have od:IsOpen D:=(V.isOpen.inter (isOpen_lt ro.abs continuous_const)).inter (Metric.isOpen_ball.preimage oc)
  have zoD:z₀∈D:=by
    refine ⟨⟨vz,?_⟩,?_⟩
    · simpa [z₀,r,eAxis] using (lt_min sp dp)
    · simpa [z₀,omega,eAxis] using (Metric.mem_ball_self e0: b∈Metric.ball b η₀)
  have prev:D⊆V:=fun _ hz=>hz.1.1
  refine ⟨⟨D,od⟩,zoD,g,F,fun i j=>⟨(sm i j).1.mono prev,(sm i j).2.mono prev⟩,
    fun z hz=>⟨det z (prev hz),axis z (prev hz)⟩,normal.mono prev,fun z hz=>screen z (prev hz),?_⟩
  intro z hz za zb
  have rp:0<r z:=by dsimp [r];positivity
  have azb:|r z|<min ε δ:=hz.1.2
  have bd:r z<min ε δ:=by simpa only [abs_of_pos rp] using azb
  have yz:e.symm (omega z)∈K:=⟨omega z,Metric.ball_subset_closedBall hz.2,rfl⟩
  obtain ⟨move,y₀,E,E₀,mark,original,zeroTime,proj⟩:=inside (r z) ⟨rp,lt_of_lt_of_le bd (min_le_left _ _)⟩ (v z,e.symm (omega z)) yz
  have kl:actualSingleNullCollarRead (gncActualLogQuadrant κ z)=(r z,v z,omega z):=by
    ext <;> simp [actualSingleNullCollarRead,gncActualLogQuadrant,omega,r,v,axisRead,eAxis]
  have inW:gncActualLogQuadrant κ z∈actualSingleNullCollarRead ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)):=by
    have u:(r z,v z,omega z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO):=⟨⟨(neg_lt_zero.mpr dp).trans rp,lt_of_lt_of_le bd (min_le_right _ _)⟩,mem_univ _,cube (Metric.ball_subset_closedBall hz.2)⟩
    exact (show actualSingleNullCollarRead (gncActualLogQuadrant κ z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO) from kl.symm ▸ u)
  have eq:E.val=I z:=by change E.val=X (actualSingleNullCollarRead (gncActualLogQuadrant κ z));rw [kl];exact original
  have reg:=every_real_positive_quadrant_of_one_genuine_periodic_arm_has_its_own_physical_full_rank_map_and_its_literal_original_positive_Killing_return H X κ T (orientedStationaryTime up T) δ O kp.ne' em.1.2.2.2.1 z za inW
  rw [ak] at reg
  have readI:I z=X (r z,v z,omega z):=congrArg X kl
  exact ⟨reg.1,(same z (prev hz) za zb).2.2 interiorSide,(same z (prev hz) za zb).1,(same z (prev hz) za zb).2.1,reg.2,fun s=>(move s).trans (congrArg (H.flow.eval _) readI.symm),
    y₀,E,E₀,mark,eq,zeroTime,proj⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_arm_with_a_missing_affine_origin_of_the_actual_signed_degree_section_has_a_smooth_metric_and_field_and_its_positive_quadrant_is_locally_isometrically_immersed_in_the_real_DOC_with_the_real_period
