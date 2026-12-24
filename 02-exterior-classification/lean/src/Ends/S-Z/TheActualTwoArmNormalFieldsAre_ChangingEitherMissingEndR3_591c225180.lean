import C30RSeatEndsTheReciprocalPositiveNormalTransitionIsOneSmoothFunctionOnTheEntireAttainedOverlapOfThatSameCompletedPhysicalArmR4
import C30RSeatEndsOneSmoothPositiveReciprocalGaugeOnTheOriginalAngularArmMatchesItsActualObserverOnAnEntireCompactTransitionAndIsExactlyUnchangedOffTheMaterialRegion
import C30RSeatEndsTheActualCompactAngularSeamOnEachOriginalArmLiesInTheOpenPartOfTheVerySamePhysicalObserversGenuineMaterialFootprintR2
open Filter Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => ℝ×(ℝ×Ω)
local notation "E₀" => SpaceTimeModel
def ActualSmoothCorrectionToTheSameMaterialPair
    {H:ClassificationInput (M:=M) (S:=S)}{E:Type*}[TopologicalSpace E](U C:Set E)
    [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C](b:U→H.originalPhysicalSeparatedDoubleSurface)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(up:Bool)(J:ℝ→ℝ×C→M)(κ:ℝ)(K:Set ↥C):Prop:=
    ∃(L:Set ↥C)(v:↥C→ℝ),IsCompact L ∧ L⊆Subtype.val ⁻¹' U ∧ ContMDiff 𝓘(ℝ,Ω) RModel ∞ v ∧ (∀y,0<v y) ∧
      (∀y∉L,∀ᶠ z in 𝓝 y,v z=1) ∧
      ∀x∈K,∀ᶠ y in 𝓝 x,∀hy:y.val∈U,let m:=b ⟨y.val,hy⟩
        ∀j:Z→M,ActualPhysicalOverlapWrittenBy J κ y m.val.point j→
          let a:=(chartAt Ω y) y;let p:=a.1 • eAxis 2+a.2 • eAxis 3
          let D:=mfderiv 𝓘(ℝ,E₀) STModel (j∘fun z:E₀=>(z 1,z 0,z 2,z 3)) p
          let f:E₀:=v y • D (if up then eAxis 0 else eAxis 1)
          let n:E₀:=(v y)⁻¹ • D (if up then eAxis 1 else eAxis 0)
          let oldF:=(A m).gaugedOutgoing (h m);let oldN:=(A m).gaugedIncoming (h m)
          f=oldF ∧ n=oldN ∧ ∀α β:ℝ,
             H.actualExpBase (m.val.point,α • f+β • n)=H.actualExpBase (m.val.point,α • oldF+β • oldN)

def ActualSeamCalibratedOriginalArm {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    (inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(Bpick:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(physicalScale:H.originalPhysicalSeparatedDoubleSurface→ℝ)(seam:Set ↥C):Prop:=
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

/-- From one actual retained arm (not a replacement for it), its own overlap
writers determine the smooth scale of both null legs in the common middle
observer's gauge. Removing that scale on the complete compact seam leaves
both normal fields and all their actual exponential flights exactly equal.
Near every truly missing angle the scale is identically one. -/
theorem the_one_genuine_completed_arm_can_be_normalized_on_its_whole_original_compact_material_seam_in_the_gauge_of_the_same_physical_observer
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(C:Set (edgeOf R.sectionSet))
    [T2Space ↥C][SecondCountableTopology ↥C](inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (B:(p:M)→TVec p)(ws:∀p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime B p) z)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    (O:Set M)(unit:∀m:H.originalPhysicalSeparatedDoubleSurface,m.val.point∈O→H.g m.val.point (B m.val.point) ((A m).gaugedOutgoing (h m))= -1)
    (K:Set ↥C)(kc:IsCompact K)
    (oo:IsOpen {y:↥C|∃e:y.val∈U,(b ⟨y.val,e⟩).val.point∈O})
    (inc:K⊆{y:↥C|∃e:y.val∈U,(b ⟨y.val,e⟩).val.point∈O})
    (arm:ActualPositiveRegisteredCompletedPhysicalArm R P k U b up C inv T a A):
    ActualSeamCalibratedOriginalArm R P k U b up C inv T a A h K:=by
  classical
  obtain ⟨ch,man,W,Bt,w,N,pos,cost,move,geom,source,chart⟩:=arm
  letI ownChart:ChartedSpace Ω C:=ch
  letI ownMan:IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
  let κ:=Real.log a/T
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-(Bt T u.2).1/(a-1))).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (V u,r • N u)
  refine ⟨ch,man,W,Bt,w,N,pos,cost,move,geom,source,?_,chart⟩
  let D:Set ↥C:={y|∃e:y.val∈U,(b ⟨y.val,e⟩).val.point∈O}
  let m:=fun v:↥D=>b ⟨v.val.val,Classical.choose v.property⟩
  have inO(v:↥D):(m v).val.point∈O:=Classical.choose_spec v.property
  have src(v:↥D):ActualPhysicalOverlapOfTheSameCompletedWedge J κ v.val (m v).val.point:=source v.val _
  have reg(v:↥D)(j:Z→M)(jok:ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point j):
      WrittenPositiveMaterialNormalTransition up v.val (m v) (A (m v)) (h (m v)) j:=by
    obtain ⟨O',_,G,F,_,_,_,_,rows,_⟩:=chart v.val
    exact (rows (Classical.choose v.property) j jok).2 _ (hp _)
  obtain ⟨s,ss,sp,normal⟩:=the_same_genuine_signed_material_arm_has_one_positive_smooth_transition_of_its_two_null_normal_fields_to_the_observer_normalized_original_material_fields_on_its_entire_open_overlap H D oo m (fun v=>A (m v)) B ws (fun v=>h (m v)) (fun v=>unit (m v) (inO v)) J κ up src reg
  obtain ⟨L',v,lc,ld,vs,vp,cut,off⟩:=a_smooth_positive_transition_of_the_two_physical_null_normals_on_one_original_arm_has_a_single_smooth_positive_reciprocal_correction_agreeing_on_a_whole_neighborhood_of_its_compact_material_seam D K oo kc inc s ss (fun x hx=>sp ⟨x,hx⟩)
  refine ⟨L',v,lc,fun x hx=>Classical.choose (ld hx),vs,vp,off,?_⟩
  intro x xk
  filter_upwards [cut x xk,oo.mem_nhds (inc xk)] with y eq yd
  intro hy old j jok ang p d f n f' n'
  let u:↥D:=⟨y,yd⟩
  obtain ⟨_,fk,nk⟩:=normal u j jok
  have sf:f=f':=by
    change v y • d (if up then eAxis 0 else eAxis 1)=f'
    change d (if up then eAxis 0 else eAxis 1)=s y • f' at fk
    have step:=congrArg (fun z:E₀=>v y • z) (show (d (if up then eAxis 0 else eAxis 1):E₀)=s y • (f':E₀) from fk)
    apply step.trans
    change v y • s y • (f':E₀)=(f':E₀)
    rw [smul_smul,eq.1,one_smul]
  have sn:n=n':=by
    change (v y)⁻¹ • d (if up then eAxis 1 else eAxis 0)=n'
    change d (if up then eAxis 1 else eAxis 0)=(s y)⁻¹ • n' at nk
    have step:=congrArg (fun z:E₀=>(v y)⁻¹ • z) (show (d (if up then eAxis 1 else eAxis 0):E₀)=(s y)⁻¹ • (n':E₀) from nk)
    apply step.trans
    change (v y)⁻¹ • (s y)⁻¹ • (n':E₀)=(n':E₀)
    rw [smul_smul,eq.2,one_smul]
  refine ⟨sf,sn,?_⟩
  intro α β
  exact congrArg (fun z:E₀=>H.actualExpBase (old.val.point,z)) (congrArg₂ (fun (k n:E₀)=>α • k+β • n) sf sn)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_genuine_completed_arm_can_be_normalized_on_its_whole_original_compact_material_seam_in_the_gauge_of_the_same_physical_observer
