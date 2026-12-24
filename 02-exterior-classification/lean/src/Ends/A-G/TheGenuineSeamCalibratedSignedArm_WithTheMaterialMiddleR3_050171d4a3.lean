import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
import C30RSeatEndsEachCorrectedJointNormalFlightOnAnAttainedGaussianArmIsTheVerySameOriginalMaterialExponentialForAllNearbyAngularLabelsAndBothPositiveParametersR4
import C30RSeatEndsTheReciprocalPositiveNormalTransitionIsOneSmoothFunctionOnTheEntireAttainedOverlapOfThatSameCompletedPhysicalArmR4
import C30RSeatEndsOneSmoothPositiveReciprocalGaugeOnTheOriginalAngularArmMatchesItsActualObserverOnAnEntireCompactTransitionAndIsExactlyUnchangedOffTheMaterialRegion
import C30RSeatEndsTheActualCompactAngularSeamOnEachOriginalArmLiesInTheOpenPartOfTheVerySamePhysicalObserversGenuineMaterialFootprintR2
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
def ActualOriginalArmFlightAtlas
    {H:ClassificationInput (M:=M) (S:=S)}{E:Type*}[TopologicalSpace E](U C:Set E)
    [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C](b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(up:Bool)(J:ℝ→ℝ×C→M)(κ T:ℝ)(K:Set ↥C):Prop:=
    ∃(D:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)(L:Set ↥C)(v:↥C→ℝ),
    IsCompact L ∧ L⊆Subtype.val ⁻¹' U ∧ ContMDiff 𝓘(ℝ,Ω) RModel ∞ v ∧ (∀y,0<v y) ∧
    (∀y∉L,∀ᶠ z in 𝓝 y,v z=1) ∧
    (∀i:C,∀hy:i.val∈U,ActualJointNormalMaterialGerm (H:=H) J κ i (b ⟨i.val,hy⟩).val.point (D i).G (D i).O) ∧
    let W:=fun i:C=>nativeArmAngularFootroom i (((D i).O:Set SpaceTimeModel)∩(D i).U)
    let X:=fun (i:C)(z:Ω×C)=>actualArmSpacetimeRead J κ i ((D i).e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)))
    (∀i,IsOpen (W i) ∧ i∈W i) ∧
    (∀i y,y∈W i→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→X i z∈H.outside) ∧
    (∀i j y,y∈W i→y∈W j→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→X i z=X j z) ∧
    (∀i y,y∈K→y∈W i→∀ᶠ z:Ω×C in 𝓝 (0,y),∀hy:z.2.val∈U,0<z.1.1→0<z.1.2→
      let m:=b ⟨z.2.val,hy⟩
      X i z=H.actualExpBase (m.val.point,z.1.1 • (B m).gaugedOutgoing (h m)+z.1.2 • (B m).gaugedIncoming (h m)))


def ActualRegisteredOriginalArmWithAllPhysicalFlights {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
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
        ActualOriginalArmFlightAtlas (H:=H) owned C bOrigin Bpick physicalScale up J κ T seam ∧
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

theorem each_seam_calibrated_original_arm_of_the_marked_degree_section_produces_its_actual_normal_flight_atlas_on_the_entire_open_wedge_and_matches_the_material_body_on_every_true_seam
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(uo:IsOpen U)(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(ks:K⊆Subtype.val ⁻¹' U)(arm:ActualSeamCalibratedOriginalArm R P k U b up C inv T a B h K):
    ActualRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K:=by
  classical
  obtain ⟨ch,man,Hobs,Bt,w,N,pv,cost,move,geom,own,corr,chart⟩:=arm
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let L₀:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (Hobs y.val.val.point))
  let κ:=Real.log a/T
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L₀ u.2) (Real.exp (κ*u.1-w u.2)-(Bt T u.2).1/(a-1))).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (V u,r • N u)
  refine ⟨ch,man,Hobs,Bt,w,N,pv,cost,move,geom,own,corr,?_,chart⟩
  have existsD(i:C):∃D:ActualNativeGaussianFermiWriter H J κ T i,∀hi:i.val∈U,
      ActualJointNormalMaterialGerm (H:=H) J κ i (b ⟨i.val,hi⟩).val.point D.G D.O:=by
    obtain ⟨O,ctr,G,F,gs,det,nf,mid,_,_,raw⟩:=chart i
    let e:=chartAt Ω i
    let X:=fun z:Z=>J z.1 (z.2.1,e.symm z.2.2)
    let old:=X∘actualSingleNullCollarRead∘gncActualLogQuadrant κ
    have phase:(fun z:E₀=>actualSingleNullCollarRead (gncActualLogQuadrant κ z))=(fun z:E₀=>(κ*z 0*z 1/2,Real.log (z 0)/κ,(z 2,z 3))) :=by
      funext z;ext <;> simp [actualSingleNullCollarRead,gncActualLogQuadrant,axisRead,eAxis]
    have eq:old=actualArmSpacetimeRead J κ i:=by funext z;exact congrArg X (congrFun phase z)
    have phys(z:E₀)(hz:z∈O)(a:0<z 0)(b:0<z 1):PhysicalRegularAt old z ∧ old z∈H.outside ∧ G z=restMassActualNativeSpacetimeTensorPull old H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull old H.F z:=⟨(raw z hz a b).1,(raw z hz a b).2.1,(raw z hz a b).2.2.1,(raw z hz a b).2.2.2.1⟩
    rw [eq] at phys
    obtain ⟨D,od,gd,_⟩:=each_actual_registered_smooth_Gaussian_wedge_writes_one_fixed_original_normal_exponential_chart_using_only_its_own_completed_metric_and_genuine_material_domain H J κ T i O ctr G F gs (fun z hz=>(det z hz).1) nf phys
    exact ⟨D,fun hi=>gd.symm ▸ od.symm ▸ mid hi⟩
  choose D middle using existsD
  obtain ⟨L,v,lc,lu,vs,vp,off,matchAt⟩:=corr
  refine ⟨D,L,v,lc,lu,vs,vp,off,middle,?_⟩
  intro W X
  let t:=actualOrientedArmNormalPair up v
  let I:=fun (i:C)(z:Ω×C)=>actualArmSpacetimeRead J κ i ((D i).e (nativeArmNormalCoord i z))
  obtain ⟨opens,doc,coc⟩:=all_the_fixed_normal_flights_of_one_real_Gaussian_arm_have_identical_original_spacetime_values_on_every_incident_angular_overlap_without_a_material_event_at_the_vertex H J κ T D
  have tc(y:C):Tendsto t (𝓝 ((0:Ω),y)) (𝓝 (0,y)):=by
    obtain ⟨z,cc⟩:=actualOrientedArmNormalPair_zero_and_continuity up v y (vs.continuous.continuousAt) (vp y)
    simpa only [t,z] using cc.tendsto
  have pos(z:Ω×C)(a:0<z.1.1)(b:0<z.1.2):0<(t z).1.1 ∧ 0<(t z).1.2:=by
    cases up <;> simp [t,actualOrientedArmNormalPair,mul_pos a (vp z.2),mul_pos b (inv_pos.mpr (vp z.2))]
  have agree(i j y:C)(hi:y∈W i)(hj:y∈W j):∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→X i z=X j z:=by
    filter_upwards [(tc y).eventually (coc i j y hi hj)] with z eq
    intro a b
    exact eq (pos z a b).1 (pos z a b).2
  refine ⟨opens,?_,agree,?_⟩
  · intro i y hy
    filter_upwards [(tc y).eventually (doc i y hy)] with z good
    intro a b; exact good (pos z a b).1 (pos z a b).2
  · intro i y yk yi
    let A₀:Set ↥C:=Subtype.val ⁻¹' U
    let m:=fun y:C=>if hy:y.val∈U then (b ⟨y.val,hy⟩).val.point else y.val.val.point
    let f:=fun y:C=>if hy:y.val∈U then (B (b ⟨y.val,hy⟩)).gaugedOutgoing (h (b ⟨y.val,hy⟩)) else (0:E₀)
    let n:=fun y:C=>if hy:y.val∈U then (B (b ⟨y.val,hy⟩)).gaugedIncoming (h (b ⟨y.val,hy⟩)) else (0:E₀)
    have own'(z:C)(hz:z∈A₀):ActualPhysicalOverlapOfTheSameCompletedWedge J κ z (m z):=by simpa only [m,dif_pos (show z.val∈U from hz)] using own z hz
    have paid:∀ᶠ z in 𝓝 y,z∈A₀→∀j:Z→M,ActualPhysicalOverlapWrittenBy J κ z (m z) j→
        let s:=chartAt Ω z z;let p:=s.1 • eAxis 2+s.2 • eAxis 3
        let d:E₀→L[ℝ]E₀:=mfderiv STModel STModel (j∘fun z:E₀=>(z 1,z 0,z 2,z 3)) p
        v z • d (if up then eAxis 0 else eAxis 1)=f z ∧
        (v z)⁻¹ • d (if up then eAxis 1 else eAxis 0)=n z:=by
      filter_upwards [matchAt y yk] with z ok
      intro hz j jj
      have hu:z.val∈U:=hz
      have jj':ActualPhysicalOverlapWrittenBy J κ z (b ⟨z.val,hu⟩).val.point j:=by simpa only [m,dif_pos hu] using jj
      have proj:=ok hu j jj'
      dsimp only
      simp only [f,n,dif_pos hu]
      exact ⟨proj.1,proj.2.1⟩
    let A:=D y
    have mt:ActualJointNormalMaterialGerm (H:=H) J κ y (m y) A.G A.O:=by
      simpa only [m,dif_pos (show y.val∈U from ks yk)] using middle y (ks yk)
    have rs:=horizon_written_spray_contDiffOn A.G A.O.isOpen (fun i j=>(A.differentiable i j).1) (fun z hz=>(A.negative z hz).ne)
    have reg:RegularSpray A.G A.O:=fun z hz=>(rs.contDiffAt ((A.O.isOpen.preimage continuous_fst).mem_nhds hz)).of_le (by simp)
    have centre:=the_flight_written_using_the_fixed_completed_arm_gives_the_same_actual_spacetime_exponential_of_the_registered_ordered_normal_pair_on_every_attained_angular_overlap H J κ y up A₀ (uo.preimage continuous_subtype_val) (ks yk) m v vs.continuous.continuousAt vp f n own' paid A.G A.O reg mt A.A A.e A.exactFlight
    filter_upwards [centre,agree i y y yi (opens y).2] with z coin localEq
    intro hy az bz
    exact (localEq az bz).trans (by simpa only [X,actualArmSpacetimeRead,m,f,n,dif_pos hy] using (coin az bz).symm)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_seam_calibrated_original_arm_of_the_marked_degree_section_produces_its_actual_normal_flight_atlas_on_the_entire_open_wedge_and_matches_the_material_body_on_every_true_seam
