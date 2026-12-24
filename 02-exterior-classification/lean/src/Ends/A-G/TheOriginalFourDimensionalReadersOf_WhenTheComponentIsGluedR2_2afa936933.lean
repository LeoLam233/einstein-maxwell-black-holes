import C30RSeatEndsTheGenuineSeamCalibratedSignedArmItselfPaysTheFixedOriginalSpacetimeFlightsOnEveryInternalAngleOverlapAndTheirExactAgreementWithTheMaterialMiddleR3
open Filter Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge GeodesicPath
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => ℝ×(ℝ×Ω)
local notation "E₀" => SpaceTimeModel
/-- One atlas of original positive spacetime readers for the whole open
ordinary arm. Its middle comparison is with the SAME actual observer,
base point, and two ordered null vectors, at all positive aspect ratios. -/
def ActualNamedOriginalArmFlightAtlas
    {H:ClassificationInput (M:=M) (S:=S)}{E:Type*}[TopologicalSpace E](U C:Set E)
    [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C](b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(up:Bool)(J:ℝ→ℝ×C→M)(κ T:ℝ)(K:Set ↥C)(Uread:↥C→Set ↥C)(write:↥C→Ω×↥C→M):Prop:=
    ∃(D:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)(L:Set ↥C)(v:↥C→ℝ),
    IsCompact L ∧ L⊆Subtype.val ⁻¹' U ∧ ContMDiff 𝓘(ℝ,Ω) RModel ∞ v ∧ (∀y,0<v y) ∧
    (∀y∉L,∀ᶠ z in 𝓝 y,v z=1) ∧
    (∀i:C,∀hy:i.val∈U,ActualJointNormalMaterialGerm (H:=H) J κ i (b ⟨i.val,hy⟩).val.point (D i).G (D i).O) ∧
    let W:=fun i:C=>nativeArmAngularFootroom i (((D i).O:Set SpaceTimeModel)∩(D i).U)
    let X:=fun (i:C)(z:Ω×C)=>actualArmSpacetimeRead J κ i ((D i).e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)))
    W=Uread ∧ X=write ∧
    (∀i,IsOpen (W i) ∧ i∈W i) ∧
    (∀i y,y∈W i→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→X i z∈H.outside) ∧
    (∀i j y,y∈W i→y∈W j→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→X i z=X j z) ∧
    (∀i y,y∈K→y∈W i→∀ᶠ z:Ω×C in 𝓝 (0,y),∀hy:z.2.val∈U,0<z.1.1→0<z.1.2→
      let m:=b ⟨z.2.val,hy⟩
      X i z=H.actualExpBase (m.val.point,z.1.1 • (B m).gaugedOutgoing (h m)+z.1.2 • (B m).gaugedIncoming (h m)))


def ActualNamedRegisteredOriginalArmWithAllPhysicalFlights {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(Bpick:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(physicalScale:H.originalPhysicalSeparatedDoubleSurface→ℝ)(seam:Set ↥C)(Uread:↥C→Set ↥C)(write:↥C→Ω×↥C→M):Prop:=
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
        ActualSmoothCorrectionToTheSameMaterialPair (H:=H) owned C bOrigin Bpick physicalScale up J κ seam ∧
        ActualNamedOriginalArmFlightAtlas (H:=H) owned C bOrigin Bpick physicalScale up J κ T seam Uread write ∧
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

theorem an_actual_original_signed_material_arm_exposes_its_own_physical_room_names_and_the_same_two_parameter_writers_for_global_gluing
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(arm:ActualRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K):
    ∃(Uread:↥C→Set ↥C)(write:↥C→Ω×↥C→M),
      ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K Uread write ∧
      (∀i,IsOpen (Uread i) ∧ i∈Uread i) ∧
      (∀i y,y∈Uread i→∀ᶠ z:Ω×↥C in 𝓝 (0,y),0<z.1.1→0<z.1.2→write i z∈H.outside) ∧
      (∀i j y,y∈Uread i→y∈Uread j→∀ᶠ z:Ω×↥C in 𝓝 (0,y),0<z.1.1→0<z.1.2→write i z=write j z) ∧
      (∀i y,y∈K→y∈Uread i→∀ᶠ z:Ω×↥C in 𝓝 (0,y),∀hy:z.2.val∈U,0<z.1.1→0<z.1.2→
        let m:=b ⟨z.2.val,hy⟩
        write i z=H.actualExpBase (m.val.point,z.1.1 • (B m).gaugedOutgoing (h m)+z.1.2 • (B m).gaugedIncoming (h m))):=by
  classical
  obtain ⟨ch,man,W,Bt,w,N,pv,cost,move,geom,own,corr,atlas,chart⟩:=arm
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  obtain ⟨D,L,v,lc,ld,vs,vp,off,mid,op,doc,ov,meet⟩:=atlas
  refine ⟨_,_,?_,op,doc,ov,meet⟩
  exact ⟨ch,man,W,Bt,w,N,pv,cost,move,geom,own,corr,⟨D,L,v,lc,ld,vs,vp,off,mid,rfl,rfl,op,doc,ov,meet⟩,chart⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_original_signed_material_arm_exposes_its_own_physical_room_names_and_the_same_two_parameter_writers_for_global_gluing
