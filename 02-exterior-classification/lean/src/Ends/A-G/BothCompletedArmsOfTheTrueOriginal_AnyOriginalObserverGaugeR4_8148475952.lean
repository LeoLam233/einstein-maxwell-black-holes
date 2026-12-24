import C30RSeatEndsAtTheSameOriginalPeriodBothOrientedHorizonArmsUseThePositiveHalfNormalizedMaterialPairWithTheTrueReversedEigenvalues
import C30RSeatEndsTheSignedOutwardColumnAtAnAttainedOriginIsTheActualVelocityOfThatSameOldGeodesicByItsPositiveMaterialHalfR3
import C30RSeatEndsTheOneActualLogarithmicArmAndItsOriginalSignedMaterialChartGiveTheTrueReciprocalLorentzTransitionAtEveryRegisteredOverlap
import C30RSeatEndsAnActualOpenMixedArmReadsItsWholeOriginalAngularOverlapInBothSmoothDirectionsDirectlyFromTheTrueR20OriginRegistryR3
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))
local notation "X" => SpaceTimeModel

/-- The actual old exponential, not merely its quotient or tangent plane, agrees
for every pair of signed normal parameters.  Both axes and the transition are
registered at the same separated mark. -/
def WrittenPositiveMaterialNormalTransition
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (up:Bool)(y:C)(m:H.originalPhysicalSeparatedDoubleSurface)(A:H.ActualDoubleAxisMark m.val)(f:ℝ)(j:Z→M):Prop:=
    let b:=(chartAt Ω y) y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
    let η:=fun z:X=>(z 1,z 0,z 2,z 3);let i:=j∘η
    let D:=mfderiv NativeSpaceTimeModel STModel i p
    let k:=if up then A.gaugedOutgoing f else A.gaugedIncoming f
    let l:=if up then A.gaugedIncoming f else A.gaugedOutgoing f
    let r:=2*H.g m.val.point (D (eAxis 0)) l
    i p=m.val.point ∧ 0<r ∧ D (eAxis 0)=r • k ∧ D (eAxis 1)=r⁻¹ • l ∧
      ∀α β:ℝ,(α*r)*(β*r⁻¹)=α*β ∧ H.actualExpBase (m.val.point,α • D (eAxis 0)+β • D (eAxis 1))=
        H.actualExpBase (m.val.point,(α*r) • k+(β*r⁻¹) • l)

private theorem registeredPositiveAtTheActualMaterialOverlap
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(side:(k l).1=up)(ordinary:l.val.point∉H.HplusClosed∩H.HminusClosed)
    (m:H.originalPhysicalSeparatedDoubleSurface)(A:H.ActualDoubleAxisMark m.val)
    (selected:H.OriginalSignedCutRayOrigin (k l).1 (k l).2 m.val)(T a f:ℝ)(tp:0<T)(ag:1<a)(fp:0<f)
    (fixed:H.originalDoubleKillingLabel T m=m)
    (out:H.framePush T m.val.point (A.gaugedOutgoing f)=a • A.gaugedOutgoing f)
    (inc:H.framePush T m.val.point (A.gaugedIncoming f)=a⁻¹ • A.gaugedIncoming f)
    (L:M×SpaceTimeModel)(w:ℝ)(B:ℝ×ℝ)(gauge:∃u:ℝ,0<u ∧ L=phaseScale u (k l).2)
    (returned:ActualAffineRead H L (H.stationaryPhase (orientedStationaryTime up T) L) B ∧ B.2=a⁻¹)
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C](J:ℝ→ℝ×C→M)(y:C)(j:Z→M)
    (own:ActualPhysicalOverlapWrittenBy J (Real.log a/T) y m.val.point j)
    (zeroRad:∀s:ℝ,J 0 (s,y)=(H.originalCenteredAffinePhase L (Real.exp ((Real.log a/T)*s-w)-B.1/(a-1))).1)
    (O:Set X)(op:IsOpen O)(G F:Cov2)
    (centre:(chartAt Ω y y).1 • eAxis 2+(chartAt Ω y y).2 • eAxis 3∈O)
    (sm:∀i l,ContDiffOn ℝ ∞ (fun z=>G z i l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i l) O)
    (row:∀z∈O,G z 0 1=1/2)
    (exterior:let c:=chartAt Ω y
         let I:=fun z:X=>J ((Real.log a/T)*z 0*z 1/2) (Real.log (z 0)/(Real.log a/T),c.symm (z 2,z 3))
         ∀z∈O,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧
         F z=restMassActualNativeSpacetimeTensorPull I H.F z ∧
         I (gncActualFourQuadrantBoost a z)=H.flow.eval (orientedStationaryTime up T) (I z)):
    WrittenPositiveMaterialNormalTransition up y m A f j:=by
  classical
  let κ:=Real.log a/T;have κp:0<κ:=div_pos (Real.log_pos ag) tp
  let b:=(chartAt Ω y) y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
  let i:=j∘fun z:X=>(z 1,z 0,z 2,z 3)
  let D:=mfderiv NativeSpaceTimeModel STModel i p
  let K:=if up then A.gaugedOutgoing f else A.gaugedIncoming f
  let N:=if up then A.gaugedIncoming f else A.gaugedOutgoing f
  let r:=2*H.g m.val.point (D (eAxis 0)) N
  obtain ⟨sel,_,half,ek,en,t,pt,old⟩:=
    both_orientations_of_a_return_on_the_same_genuine_material_axis_mark_have_the_same_positive_half_pair_and_the_true_reciprocal_growth_in_their_original_time m A T a f ag fp fixed out inc up
  obtain ⟨ip,_,_,_,_,compare⟩:=
    the_same_original_registered_signed_writer_of_a_physical_logarithmic_arm_has_both_reciprocal_normal_scales_without_an_extra_return_or_metric_row_on_the_origin H J κ (orientedStationaryTime up T) a ag y m.val.point j own O op G F centre sm row exterior
  obtain ⟨nr,d0,d1,_,exp⟩:=compare K N half ek en
  have sel':H.actualSeparatedStationaryHomeomorph (orientedStationaryTime (k l).1 T) m.val=m.val:=by rwa [side]
  obtain ⟨u,pu,lr⟩:=gauge
  have aff:ActualAffineRead H (phaseScale u (k l).2) (H.stationaryPhase (orientedStationaryTime (k l).1 T) (phaseScale u (k l).2)) B:=by rw [←lr,side];exact returned.1
  obtain ⟨_,_,_,a',_,_,_,_,bval,_,_,_,domain,foot,_,_⟩:=
    the_ordinary_R20_matched_origin_and_every_true_positive_observer_normalization_put_the_whole_completed_axis_on_the_same_original_affine_ray_up_to_one_constant_positive_scale R mk l ordinary m.val selected T tp sel' u w pu B aff
  have aa:a'=a:=inv_inj.mp ((congrArg Prod.snd bval).symm.trans returned.2)
  subst a'
  have dom:-(B.1/(a-1))∈H.originalCenteredAffineDomain L:=by simpa only [lr] using domain
  have c0:(H.originalCenteredAffinePhase L (-(B.1/(a-1)))).1=m.val.point:=by simpa only [lr] using foot
  have col:=the_first_normal_of_the_genuine_signed_material_writer_is_the_actual_normalized_affine_velocity_at_the_original_attained_point H J κ w (B.1/(a-1)) κp y m.val.point j own L dom c0 zeroRad
  obtain ⟨_,d,pd,v⟩:=
    the_normalized_signed_phase_of_the_actual_completed_arm_at_zero_is_a_strictly_positive_multiple_of_the_true_selected_original_material_axis_in_every_registration_of_that_same_label R mk l ordinary m.val A selected T tp sel' u w pu B a returned.2 aff
  have original:D (eAxis 0)=d • (A.phase up).2:=by
    change Real.exp (-w) • (H.originalCenteredAffinePhase (phaseScale u (k l).2) (-(B.1/(a-1)))).2=d • (A.phase (k l).1).2 at v
    rw [←lr,side] at v
    exact col.trans v
  have ratio:D (eAxis 0)=(d/t) • K:=by
    change K=t • (A.phase up).2 at old
    rw [old,smul_smul,div_mul_cancel₀ _ pt.ne'];exact original
  let gfun:=fun x:SpaceTimeModel=>H.g m.val.point x N
  have scale(q:ℝ):gfun (q • K)=q*(1/2):=by
    have e:=congrArg (fun F:SpaceTimeModel→L[ℝ]ℝ=>F N) ((H.g m.val.point).map_smul q K)
    change H.g m.val.point (q • K) N=q*H.g m.val.point K N at e
    exact e.trans (congrArg (q*·) half)
  have sides:r*(1/2)=(d/t)*(1/2):=(scale r).symm.trans ((congrArg gfun (d0.symm.trans ratio)).trans (scale _))
  have equal:r=d/t:=by linarith only [sides]
  have pos:0<r:=equal.symm ▸ div_pos pd pt
  refine ⟨ip,pos,d0,d1,?_⟩
  intro α β
  refine ⟨?_,exp α β⟩
  calc (α*r)*(β*r⁻¹)=α*β*(r*r⁻¹):=by ring
       _=α*β:=by rw [mul_inv_cancel₀ nr,mul_one]


private theorem registeredPhysicalFutureOpenPos(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem registeredPhysicalOrdinarySignPos {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M] (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ registeredPhysicalFutureOpenPos H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=registeredPhysicalFutureOpenPos H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩



/-- True coordinate changes for precisely this signed chart and this actual
label, with both entire inverse germs and preservation of the separated origin. -/
def WrittenMaterialAngularGerm {H:ClassificationInput (M:=M) (S:=S)}
    {E:Type*}[TopologicalSpace E](U C:Set E)(b:U→H.originalPhysicalSeparatedDoubleSurface)
    [ChartedSpace Ω C](y:C)(hy:y.val∈U)(j:Z→M)(A:H.ActualDoubleAxisMark (b ⟨y.val,hy⟩).val):Prop:=
    let c:=chartAt Ω y;let z:=c y;let W:=fun v:Ω=>j (0,0,v)
    let old:=A.room.actualAngularLipImmersion;let angle:=A.room.actualDoubleAngle
    let forward:=angle∘W
    ∃reader:M→Ω,let backward:=reader∘old
      forward z=0 ∧ backward 0=z ∧ ContDiffAt ℝ ∞ forward z ∧ ContDiffAt ℝ ∞ backward 0 ∧
      (∀ᶠ v:Ω in 𝓝 z,backward (forward v)=v) ∧
      (∀ᶠ v:OriginalCornerTransversePlane A.room.axis in 𝓝 0,forward (backward v)=v) ∧
      ∀ᶠ v:C in 𝓝 y,∃vh:v.val∈U,W (c v)=(b ⟨v.val,vh⟩).val.point ∧
        forward (c v)=angle (b ⟨v.val,vh⟩).val.point ∧ backward (angle (b ⟨v.val,vh⟩).val.point)=c v

def ActualPositiveRegisteredCompletedPhysicalArm {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(Bpick:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):Prop:=
    let bOrigin:=b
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
         let I:=𝓘(ℝ,ℝ×ℝ);let modelP:=RModel.prod I;let D:=fun v=>mfderiv modelP STModel V v
         ((∀v,K v∈H.originalCenteredAffineDomain (L v.2)) ∧
          (∀y:C,∃u:ℝ,0<u ∧ L y=phaseScale u (k y.val).2) ∧
          (∀y:C,move T y=y ∧ (B T y).2=a⁻¹) ∧
          (∀y:C,∀l:ℝ×ℝ,l≠0→0<H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) y l l)) ∧
         (∀s y,ActualAffineRead H (L (move s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y)) ∧
         ContMDiff modelP STModel ∞ V ∧
         (∀v l r,Q.g (V v) (D v l) (D v r)=H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) v.2 l.2 r.2) ∧
         (∀v,Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀l:ℝ×ℝ,Q.g (V v) (D v (0,l)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0) ∧
         ActuallyNormalizedPositiveAffineClock move B A w κ ∧
         ContMDiff I RModel ∞ (fun y:C=>(Real.log (A y)+w y)/κ) ∧
         (∀y:C,V ((Real.log (A y)+w y)/κ,y)=y.val.val.point) ∧
         (∀s v,H.stationaryPhase (orientedStationaryTime up s) (V v,N v)=
           (V (v.1+s,move s v.2),N (v.1+s,move s v.2)))) ∧
        (∀y:C,∀hy:y.val∈U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ y (b ⟨y.val,hy⟩).val.point) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let b:=e y
          let writeJ:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
          let Y:=writeJ∘actualSingleNullCollarRead;let I:=Y∘gncActualLogQuadrant κ
          let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
          ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃g F:Cov2,
            (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U) ∧
            (∀z∈U,(g z).det<0 ∧ g z 0 1=1/2 ∧ g z 1 1=0 ∧ g z 1 2=0 ∧ g z 1 3=0) ∧
            ActualRegisteredNormalFormOfTheCompletedArm κ T g U ∧
            (∀hy:y.val∈owned,ActualJointNormalMaterialGerm (H:=H) J κ y (origin y.val hy) g U) ∧
            (∀hy:y.val∈owned,∀j:ℝ×(ℝ×(ℝ×ℝ))→M,ActualPhysicalOverlapWrittenBy J κ y (origin y.val hy) j→
              WrittenMaterialAngularGerm owned C bOrigin y hy j (Bpick (bOrigin ⟨y.val,hy⟩)) ∧
              ∀f:ℝ,0<f→WrittenPositiveMaterialNormalTransition up y (bOrigin ⟨y.val,hy⟩) (Bpick (bOrigin ⟨y.val,hy⟩)) f j) ∧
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

/-- Actual use: preserve the same W, affine return, stationary height, genuine J,
original signed-chart witnesses, completed fields, and every joint-normal flight
of the input packet. The positive transition at every material overlap is output
for ALL observer gauges and ALL signed writers belonging to that same J. -/
theorem each_returning_original_arm_of_the_actual_R20_section_produces_the_positive_normal_transition_on_all_of_its_registered_material_overlaps_in_any_gauge_of_the_same_origin
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(tp:0<T)(gain:1<a)(A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(co:IsOpen C)
    (origin:∀v:U,H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 (b v).val)
    (side:∀y∈C,y.val.point∈(if up then H.Hplus else H.Hminus))
    (atMark:∀v:U,v.val∈C→let m:=b v;H.originalDoubleKillingLabel T m=m ∧ ∀f:ℝ,0<f→
      H.framePush T m.val.point ((A m).gaugedOutgoing f)=a • (A m).gaugedOutgoing f ∧
      H.framePush T m.val.point ((A m).gaugedIncoming f)=a⁻¹ • (A m).gaugedIncoming f)
    (arm:ActualRegisteredCompletedPhysicalArm R P k U b up C inv T a):
    ActualPositiveRegisteredCompletedPhysicalArm R P k U b up C inv T a A:=by
  classical
  obtain ⟨ch,man,W,B,w,N,pos,price,smooth,geom,mat,charts⟩:=arm
  letI ownChart:ChartedSpace Ω C:=ch
  letI ownMan:IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
  let κ:=Real.log a/T
  let axis:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-(B T u.2).1/(a-1))).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (axis u,r • N u)
  let motion:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
  refine ⟨ch,man,W,B,w,N,pos,price,smooth,geom,mat,?_⟩
  intro y
  obtain ⟨O,pin,G,F,sm,gr,form,joint,screen,ex⟩:=charts y
  refine ⟨O,pin,G,F,sm,gr,form,joint,?_,screen,ex⟩
  intro hy j own
  refine ⟨the_two_genuine_angular_changes_at_every_real_material_overlap_on_an_open_R20_arm_are_already_supplied_by_the_motion_and_sided_registry_of_the_same_original_section R P k U b uo dyn C co J κ mat y hy j own (A (b ⟨y.val,hy⟩)),?_⟩
  intro f fp
  let l:U:=⟨y.val,hy⟩
  obtain ⟨ks,ord⟩:=registeredPhysicalOrdinarySignPos R dyn.mark y.val up (side y.val y.property)
  obtain ⟨fixed,normal⟩:=atMark l y.property
  obtain ⟨out,inc⟩:=normal f fp
  obtain ⟨⟨_,gu,rts,_⟩,aff,_⟩:=geom
  have atT:ActualAffineRead H (L y) (H.stationaryPhase (orientedStationaryTime up T) (L y)) (B T y) ∧ (B T y).2=a⁻¹:=by
    have mv:motion T y=y:=(rts y).1
    have h:ActualAffineRead H (L (motion T y)) (H.stationaryPhase (orientedStationaryTime up T) (L y)) (B T y):=aff T y
    rw [mv] at h
    exact ⟨h,(rts y).2⟩
  have zeroRad(s:ℝ):J 0 (s,y)=(H.originalCenteredAffinePhase (L y) (Real.exp (κ*s-w y)-(B T y).1/(a-1))).1:=by
    change Q.actualExpBase (axis (s,y),(0:ℝ) • N (s,y))=axis (s,y)
    rw [zero_smul]
    have eqp: Q.actualExpPhase (axis (s,y),0)=((axis (s,y),0):M×SpaceTimeModel):=Q.actualExpPhase_zero_launch (axis (s,y))
    exact (congrArg (fun x:M×SpaceTimeModel=>x.1) eqp : (Q.actualExpPhase (axis (s,y),0)).1=((axis (s,y),0):M×SpaceTimeModel).1)
  apply registeredPositiveAtTheActualMaterialOverlap R dyn.mark y.val up ks ord (b l) (A (b l)) (origin l) T a f tp gain fp fixed out inc (L y) (w y) (B T y) (gu y) atT J y j own zeroRad O O.isOpen G F pin sm (fun z hz=>(gr z hz).2.1)
  intro e I z oz za zb
  let XX:=fun v:Z=>J v.1 (v.2.1,e.symm v.2.2)
  let old:=XX∘actualSingleNullCollarRead∘gncActualLogQuadrant κ
  have funcs:(fun v:SpaceTimeModel=>actualSingleNullCollarRead (gncActualLogQuadrant κ v))=
      (fun v:SpaceTimeModel=>(κ*v 0*v 1/2,Real.log (v 0)/κ,(v 2,v 3))) :=by
    funext q;ext <;> simp [actualSingleNullCollarRead,gncActualLogQuadrant,axisRead,eAxis]
  have hfun:old=I:=by
    funext q;exact congrArg XX (congrFun funcs q)
  have h : G z=restMassActualNativeSpacetimeTensorPull old H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull old H.F z ∧
      old (gncActualFourQuadrantBoost a z)=H.flow.eval (orientedStationaryTime up T) (old z):=
    ⟨(ex z oz za zb).2.2.1,(ex z oz za zb).2.2.2.1,(ex z oz za zb).2.2.2.2.1⟩
  rwa [hfun] at h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_returning_original_arm_of_the_actual_R20_section_produces_the_positive_normal_transition_on_all_of_its_registered_material_overlaps_in_any_gauge_of_the_same_origin
