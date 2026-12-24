import C30RSeatEndsOnEveryAttainedPointOfTheCompletedWedgeTheActualPositiveLogarithmicFlightContinuesAsALocalPhysicalDiffeomorphismAcrossBothNormalAxesR5
import C30RSeatEndsAtEachActuallyRegisteredCornerBothMaterialFieldsAndAllTheirDerivativesAgreeWithTheCompletedArmOnItsWholeClosedPhysicalQuadrantR4
import C30RSeatEndsTheSmoothCornerAtEveryMissingOriginalAffineOriginHasTheSamePhysicalMetricItsFullRankDOCQuadrantAndItsActualStationaryPeriodInOneNativeChartR7
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => (ℝ×Ω)
local notation "IΩ" => 𝓘(ℝ,Ω)
local notation "I₀" => 𝓘(ℝ,E₀)

/-- The material comparison and the missing-quadrant metric are produced
FOR THE SAME fields, angle chart, observer W, affine read B and reference.
The true positive period is the one fixed by the original component. -/
def ActualMixedArmAndItsOwnMaterialOverlapsOnTheSameAngle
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
        (∀y:C,(y.val.val.point∉H.HplusClosed∩H.HminusClosed)→(k y.val).1=up→
             ∀m:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 m.val→
             H.originalDoubleKillingLabel T m=m→ActualPhysicalOverlapOfTheSameCompletedWedge J κ y m.val.point) ∧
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
              ∃(y₀:C)(E Ezero:H.actualOutsideOpen),let v:=Real.log (axisRead 0 z)/κ
                y₀.val=P (orientedStationaryTime up (-v)) (e.symm (z 2,z 3)).val ∧
                E.val=I z ∧ Ezero.val=J (κ*z 0*z 1/2) (0,y₀) ∧ H.actualOrbitProjection E=H.actualOrbitProjection Ezero

theorem the_same_R20_partly_missing_arm_owns_a_smooth_metric_and_field_at_every_label_and_a_signed_original_spacetime_inverse_at_every_actually_registered_material_origin
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {R:OriginalC30RSignedDegreeSection H}{P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{up:Bool}{C:Set (edgeOf R.sectionSet)}
    {inv:∀s y,y∈C→P s y∈C}{T a:ℝ}(tp:0<T)(gain:1<a)
    (arm:OriginalMixedArmOwnsItsActualGaussianHalf R P k up C inv T a)
    (marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k):
    ActualMixedArmAndItsOwnMaterialOverlapsOnTheSameAngle R P k up C inv T a:=by
  classical
  unfold ActualMixedArmAndItsOwnMaterialOverlapsOnTheSameAngle
  intro Q
  obtain ⟨ch,man,W,B,w,N,hpos,price,smoothAct,geom,charts⟩:=
    each_arm_with_a_missing_affine_origin_of_the_actual_signed_degree_section_has_a_smooth_metric_and_field_and_its_positive_quadrant_is_locally_isometrically_immersed_in_the_real_DOC_with_the_real_period tp gain arm
  letI ownChart:ChartedSpace Ω C:=ch
  letI ownMan:IsManifold IΩ ∞ C:=man
  refine ⟨ch,man,W,B,w,N,hpos,price,smoothAct,geom,?_,charts⟩
  intro y ordinary side m own fixed
  let κ:=Real.log a/T;have kp:0<κ:=div_pos (Real.log_pos gain) tp
  let c:=chartAt Ω y;let b:=c y;let x:E₀:=(0,b);let p:=m.val.point
  let L:=fun u:C=>(u.val.val.point,horizonObserverNormalize (Q.g u.val.val.point) (k u.val).2.2 (W u.val.val.point))
  let A₀:=fun z:C=>(B T z).1/(a-1)
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A₀ u.2)).1
  let phase:=fun (A:ℝ)(z:C)=>phaseScale (Real.exp (-w z)) (H.originalCenteredAffinePhase (L z) (Real.exp (-w z)*A-A₀ z))
  let move:=fun (s:ℝ)(u:C)=>(⟨P (orientedStationaryTime up s) u.val,inv _ _ u.property⟩:C)
  obtain ⟨⟨dom,gauge,returns,σ⟩,aff,vs,diagonal,normals,clock,hSmooth,cutTrace,moveN⟩:=geom
  have Tread(u:C):ActualAffineRead H (L u) (H.stationaryPhase (orientedStationaryTime up T) (L u)) (B T u) ∧ (B T u).2=a⁻¹:=by
    have mv:move T u=u:=(returns u).1
    have old:ActualAffineRead H (L (move T u)) (H.stationaryPhase (orientedStationaryTime up T) (L u)) (B T u):=aff T u
    rw [mv] at old;exact ⟨old,(returns u).2⟩
  obtain ⟨s,sp,U,uo,ux,hF,axis,allAttained,posAxis,sray,jet,vn⟩:=
    in_the_actual_R20_ordinary_half_the_signed_physical_axis_of_its_completed_chart_is_the_same_original_affine_ray_at_every_attained_parameter_and_returns_to_the_genuine_separated_origin R marks (Subtype.val:C→edgeOf R.sectionSet) up L B w T a tp gain gauge Tread dom vs y ordinary side m own fixed
  let F:=fun z:E₀=>H.actualExpBase ((phase s (c.symm z.2)).1,(z.1-s) • (phase s (c.symm z.2)).2)
  have F0:F x=p:=hF
  let Z:=fun z:E₀=>(Real.log z.1/κ,c.symm z.2)
  have value(z:E₀)(hp:0<z.1):F z=V (Z z):=by
    refine (posAxis z hp).trans ?_
    let y':=c.symm z.2
    have e:Real.exp (κ*(Real.log z.1/κ)-w y')=Real.exp (-w y')*z.1:=by
      rw [show κ*(Real.log z.1/κ)=Real.log z.1 by field_simp [kp.ne'],sub_eq_add_neg,Real.exp_add,Real.exp_log hp,mul_comm]
    change (H.originalCenteredAffinePhase (L y') (Real.exp (-w y')*z.1-A₀ y')).1=(H.originalCenteredAffinePhase (L y') (Real.exp (κ*(Real.log z.1/κ)-w y')-A₀ y')).1
    rw [e]
  have Fs:∀ᶠ z in 𝓝 x,ContMDiffAt I₀ STModel ∞ F z ∧ (0<z.1→F z=V (Z z)):=by
    filter_upwards [uo.mem_nhds ux] with z oz;exact ⟨axis z oz,value z⟩
  have cp:(phase 0 y).1=p:=((sray.self_of_nhds).symm.trans hF)
  have vsource:(phase 0 y).1∈(extChartAt STModel p).source:=cp.symm ▸ mem_extChartAt_source p
  have nz:chartForward p (phase 0 y).1 (phase 0 y).2≠0:=by
    intro z
    exact vn ((chartBackward_forward p _ vsource _).symm.trans ((congrArg (chartBackward p (phase 0 y).1) z).trans (map_zero _)))
  have ep:ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (F x):=contMDiffAt_extChartAt' (by rw [F0];exact mem_chart_source _ _)
  have sf:ContDiffAt ℝ ∞ ((extChartAt STModel p)∘F) x:=contMDiffAt_iff_contDiffAt.mp (ep.comp x Fs.self_of_nhds.1)
  have lin:HasDerivAt (fun t:ℝ=>(t,b)) (((1:ℝ),(0:Ω)):E₀) 0:=(hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 b)
  have sfF:HasFDerivAt ((extChartAt STModel p)∘F) (fderiv ℝ ((extChartAt STModel p)∘F) x) ((fun t:ℝ=>(t,b)) 0):=(sf.differentiableAt (by simp)).hasFDerivAt
  have curv := HasFDerivAt.comp_hasDerivAt_of_eq (l:=((extChartAt STModel p)∘F))
      (l':=fderiv ℝ ((extChartAt STModel p)∘F) x) (f:=fun t:ℝ=>(t,b)) (f':=(((1:ℝ),(0:Ω)):E₀)) (0:ℝ) sfF lin rfl
  have equal:HasDerivAt (fun t:ℝ=>extChartAt STModel p (F (t,b))) (fderiv ℝ ((extChartAt STModel p)∘F) x (1,0)) 0:=curv
  have nonzero:fderiv ℝ ((extChartAt STModel (F x))∘F) x (1,0)≠0:=by rw [F0];exact (equal.unique jet).trans_ne nz
  let γ:=H.actualOrdinarySectionForm (fun q:C=>q.val.val.point)
  obtain ⟨W',_,⟨O,op,atO,reg,matchJ⟩,back⟩:=
    every_attained_material_axis_of_a_true_logarithmic_arm_supplies_the_inverse_of_its_own_positive_Gaussian_quadrant_in_the_original_spacetime Q V N γ κ kp y F vs diagonal σ normals Fs nonzero
  let j:=fun z:ℝ×E₀=>Q.actualExpBase (F z.2,z.1 • W' z.2)
  have zero:j (0,x)=p:=by
    change Q.actualExpBase (F x,(0:ℝ) • W' x)=p
    rw [zero_smul];have eq:=congrArg (fun u:M×SpaceTimeModel=>u.1) (Q.actualExpPhase_zero_launch (F x));exact eq.trans F0
  have Fzero : F ((0:ℝ),(chartAt Ω y) y)=m.val.point:=F0
  simp only [Fzero] at reg back
  change ∃j:ℝ×E₀→M,j (0,x)=p ∧ _
  refine ⟨j,zero,?_,?_⟩
  · exact ⟨O,op,atO,fun z h=>reg z h,fun z h hp=>matchJ z h hp⟩
  · exact back
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_R20_partly_missing_arm_owns_a_smooth_metric_and_field_at_every_label_and_a_signed_original_spacetime_inverse_at_every_actually_registered_material_origin
