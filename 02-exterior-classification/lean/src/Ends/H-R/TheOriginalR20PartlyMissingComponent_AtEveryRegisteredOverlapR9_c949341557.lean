import C30RSeatEndsEveryAttainedPartOfTheOriginalPartlyMissingComponentUsesTheSameSmoothPhysicalCornerChartAsItsActualCompletedGaussianFieldsR5
import C30RSeatEndsThePhysicallyRegisteredOldAndCompletedTwoAxisChartsShareTheirActualJointNormalFlightOnTheWholePositiveWedgeR2
import C30RSeatEndsTheOriginalMarkedSectionItselfProducesTheRealCommonPeriodAndBothPeriodicPhysicalOpenGaussianSourcesAtEveryMissingBifurcationOriginR4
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


private theorem registeredPhysicalFutureOpen(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem registeredPhysicalOrdinarySign {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M] (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ registeredPhysicalFutureOpen H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=registeredPhysicalFutureOpen H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩


/-- One actual zero-time reference on the whole arm. A physical old chart
is asserted exactly where the original labelled-origin map b is defined.
The true ordinary cut trace h, normalization w, material normal, all
stationary times and the metric/F completion use the SAME witnesses. -/
def ActualRegisteredCompletedPhysicalArm {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ):Prop:=
    let owned:=U
    let origin:=fun (y:edgeOf R.sectionSet)(hy:y∈owned)=>(b ⟨y,hy⟩).val.point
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
        (∀y:C,∀hy:y.val∈U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ y (b ⟨y.val,hy⟩).val.point) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let b:=e y
          let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
          let Y:=X∘actualSingleNullCollarRead;let I:=Y∘gncActualLogQuadrant κ
          let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
          ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃g F:Cov2,
            (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧
            (∀z∈U,(g z).det<0 ∧ g z 0 1=1/2 ∧ g z 1 1=0 ∧ g z 1 2=0 ∧ g z 1 3=0) ∧
            ActualRegisteredNormalFormOfTheCompletedArm κ T g U ∧
            (∀hy:y.val∈owned,ActualJointNormalMaterialGerm (H:=H) J κ y (origin y.val hy) g U) ∧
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

/-- The open cover and both types of local coordinates are produced by the actual original S₁, with the intersection tracked by its precise material label. -/
theorem the_actual_marked_degree_one_cut_has_a_finite_missing_origin_partition_with_its_own_two_completed_physical_arms_and_the_true_original_spacetime_chart_at_every_registered_overlap
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,
      (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
      let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
      ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
        IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
        (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
        (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
        ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,
         (c.val∩U).Nonempty→(c.val\U).Nonempty→
          ∃T a κ:ℝ,0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y∈c.val,P T y=y) ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ∀up,IsCompact (K up) ∧ K up⊆V up ∧ IsOpen (V up) ∧ V up⊆c.val ∧
                (∀y∈V up,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
                ∃inv:∀s y,y∈V up→P s y∈V up,ActualRegisteredCompletedPhysicalArm R P k U b up (V up) inv T a :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,cover,invU,dyn,orig,act,B,body⟩:=
    the_same_raw_acausal_degree_one_section_meeting_every_true_stationary_orbit_itself_produces_the_physical_period_and_both_true_periodic_Gaussian_sources_on_either_side_of_all_its_missing_origins H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,cover,invU,dyn,orig,act,B,?_⟩
  intro c present missing
  obtain ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrig,K,V,complement,disK,disV,sides⟩:=body c present missing
  refine ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrig,K,V,?_,complement,disK,disV,?_⟩
  · intro x hx
    by_cases hu:x∈U
    · exact Or.inl hu
    · have hK:x∈K true∪K false:=complement ▸ (show x∈c.val\U from ⟨hx,hu⟩)
      exact Or.inr (hK.elim (fun h=>Or.inl ((sides true).2.1 h)) (fun h=>Or.inr ((sides false).2.1 h)))
  · intro up
    obtain ⟨comp,sub,op,all,side,sat,arm⟩:=sides up
    refine ⟨comp,sub,op,all,side,sat,?_⟩
    obtain ⟨ch,man,W,D,w,N,pos,price,sm,geom,physical,charts⟩:=
      the_same_R20_partly_missing_arm_owns_a_smooth_metric_and_field_at_every_label_and_a_signed_original_spacetime_inverse_at_every_actually_registered_material_origin tp gt arm dyn.mark
    letI ownCharts:ChartedSpace (ℝ×ℝ) (V up):=ch
    letI ownMan:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (V up):=man
    let Q:=if up then H else H.horizonTimeReverse
    let L:=fun y:(V up)=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
    let axis:=fun v:ℝ×(V up)=>(H.originalCenteredAffinePhase (L v.2) (Real.exp ((Real.log a/T)*v.1-w v.2)-(D T v.2).1/(a-1))).1
    let J₀:=fun (r:ℝ)(v:ℝ×(V up))=>Q.actualExpBase (axis v,r • N v)
    have material : ∀y:(V up),∀hy:y.val∈U,
        ActualPhysicalOverlapOfTheSameCompletedWedge
          J₀
          (Real.log a/T) y (b ⟨y.val,hy⟩).val.point:=by
      intro y hy
      let l:U:=⟨y.val,hy⟩
      obtain ⟨bSign,one⟩:=registeredPhysicalOrdinarySign R dyn.mark y.val up (side y.val y.property)
      have event:H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 (b l).val:=(orig l (b l)).mpr rfl
      exact physical y one bSign (b l) event (atOrig l (all y.property)).1
    refine ⟨ch,man,W,D,w,N,pos,price,sm,geom,material,?_⟩
    intro y
    obtain ⟨O,pin,g,F,gs,gdet,shape,screen,pair⟩:=charts y
    refine ⟨O,pin,g,F,gs,gdet,shape,?_,screen,pair⟩
    intro hy
    apply the_registered_completed_chart_has_its_original_joint_normal_exponential_at_the_same_actual_mark H J₀ (Real.log a/T) T y (b ⟨y.val,hy⟩).val.point g O O.isOpen pin
      (material y hy) (fun i j=>(gs i j).1) (fun z hz=>(gdet z hz).1) shape
    intro cHere kHere z hz za zb
    have h:= (pair z hz za zb).2.2.1
    change g z=restMassActualNativeSpacetimeTensorPull kHere H.g z
    have funcs : (fun q:SpaceTimeModel=>actualSingleNullCollarRead (gncActualLogQuadrant (Real.log a/T) q))=
        (fun q:SpaceTimeModel=>((Real.log a/T)*q 0*q 1/2,Real.log (q 0)/(Real.log a/T),(q 2,q 3))) :=by
      funext q;ext <;> simp [actualSingleNullCollarRead,gncActualLogQuadrant,axisRead,eAxis]
    let XX:=fun v:ℝ×(ℝ×(ℝ×ℝ))=>J₀ v.1 (v.2.1,cHere.symm v.2.2)
    let κ₀:=Real.log a/T
    have hp:g z=restMassActualNativeSpacetimeTensorPull
        (fun q:SpaceTimeModel=>XX (actualSingleNullCollarRead (gncActualLogQuadrant κ₀ q))) H.g z:=h
    have he:(fun q:SpaceTimeModel=>XX (actualSingleNullCollarRead (gncActualLogQuadrant κ₀ q)))=kHere:=by
      funext q
      exact congrArg XX (congrFun funcs q)
    exact hp.trans (congrArg (fun f:SpaceTimeModel→M=>restMassActualNativeSpacetimeTensorPull f H.g z) he)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_marked_degree_one_cut_has_a_finite_missing_origin_partition_with_its_own_two_completed_physical_arms_and_the_true_original_spacetime_chart_at_every_registered_overlap
