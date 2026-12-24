import C30RSeatSpin.OriginalPhysicalTheSameNormalizedFillingBookNaturallyIndexesItsLiteralRawSpheresForTheMeasuredForwardArgumentsR3
import C30RSeatSpin.OriginalPhysicalTheLiteralHarmonicCartesianRestrictionIsTheSameMatchedLogRoomUsedByTheOldMassBook
import C30RSeatSpin.OriginalPhysicalTheMatchedADMInverseKeepsTheSameFourOriginalHarmonicWavesAndTheirSpatialContraction
import integration_tod3.RestActualOriginalGraphNativeADMBook

namespace EMClassification.Tod3.Recovery

open Set Filter Function Tod4 RestHarmonic ChartCovariance C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

local notation "Q" => OrbitSpace H.flow H.outside

/-- Prepare the raw forward labels, their actual material spheres and
compact complements, and the harmonic room used by the oriented Gauss
book. This uses the already solved old atlas, and never selects a graph or
changes the actual harmonic printer, its inverse, or its four waves. -/
theorem c30rTod2_the_same_solved_old_atlas_pays_its_literal_forward_marks_and_harmonic_room_without_reselecting_a_section
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    (sameInverse:∀z,N.A.inverseChart z=adm.A.inverseChart z)
    (Lips:∃p:NNReal,p<1 ∧ LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement adm.u))
    (origin:normOriginalRestHarmonicSpatialDisplacement adm.u 0=0)
    (R:OriginalC30RSignedDegreeSection H)(hasInner:Nonempty (edgeComponents R.sectionSet))
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (old C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph Q (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (raw:C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀p∈eAF.source,(eAF p).1=Real.log ‖k p‖)
    (l:OpenPartialHomeomorph Q (ℝ×ULift ActualEndUnitSphere)) (a:ℝ)
    (ltar:l.target=Ioi a×ˢ(univ:Set (ULift ActualEndUnitSphere)))
    (room0:(C.room none:Set Q)=l.source)(read0:C.depth none=fun p=>(l p).1)
    (registered:∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.depth (some i)=fun p=>((U i).chart p).1)
    (src:l.source=eAF.source)
    (writ:∀p,l p=((eAF p).1,ULift.up (eAF p).2))
    {w₁:Q→ℝ}(K:RestMassActualOneGraphNativeADMBook H τ N w₁ k):
    letI:=H.actualOrbitChartedSpace
    ∃(n:ℕ)(mark:Fin n≃edgeComponents R.sectionSet)
      (W:∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C K.atlas)
      (eOld:OpenPartialHomeomorph Q SpaceModel)(o:Q)(k₀:NNReal),
      Nonempty (Fin n) ∧
      Pairwise (fun i j:Fin n=>Disjoint (W (mark i)).I.source (W (mark j)).I.source) ∧
      (let T:Option (Fin n)→ℕ→Set Q:=fun
        | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
        | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
       ∀j,IsCompact (⋃i,T i j)ᶜ) ∧
      N.productRadius≤r ∧ N.cutRadius≤r ∧ 0<r ∧
      eOld.target={y:SpaceModel|r<‖y‖} ∧ eOld.source=(C.room none:Set Q) ∧
      eOld.source={q:Q|q∈k.source ∧ r<‖k q‖} ∧
      (eOld:Q→SpaceModel)=(k:Q→SpaceModel) ∧ (eOld.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q) ∧
      o∈eOld.source ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target ∧
      (∀y∈eOld.target,(N.product (0,eOld.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y)) ∧
      k₀<1 ∧ LipschitzWith k₀ (normOriginalRestHarmonicSpatialDisplacement N.u) ∧
      normOriginalRestHarmonicSpatialDisplacement N.u 0=0:=by
  classical
  letI:=H.actualOrbitChartedSpace

  obtain ⟨n,mark,W,sep,compact,_⟩:=
    the_exact_raw_and_normalized_collars_of_the_same_solved_book_supply_full_material_forward_products_and_the_identical_harmonic_ADM_domains
      adm N R D old C e U raw k eAF r rp AF l a ltar room0 read0
      src writ rad registered K.atlas K.smoothCharts.2
  have outerRoom:(C.room none:Set Q)=eAF.source:=room0.trans src
  have trueDepth:∀q∈eAF.source,C.depth none q=Real.log ‖k q‖:=by
    intro q hq
    exact (congrFun read0 q).trans ((congrArg Prod.fst (writ q)).trans (rad q hq))
  obtain ⟨eOld,productRadius,cutRadius,pos,target,source,write,back,fw,inv,_,cut⟩:=
    c30rTod5_the_same_matched_outer_log_room_is_the_literal_restricted_original_Harmonic_cartesian_domain_for_the_old_mass
      N C k eAF r AF outerRoom trueDepth
  obtain ⟨_,_,_,_,_,afsource,_,_,_⟩:=AF
  have exactSource:eOld.source={q:Q|q∈k.source ∧ r<‖k q‖}:=source.trans (outerRoom.trans afsource)
  obtain ⟨y,hy⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel r
  have yt:y∈eOld.target:=by rw [target];exact hy
  let o:Q:=eOld.symm y
  obtain ⟨p,p1,lip⟩:=Lips
  have matchWaves:=the_same_actual_ADM_inverse_requires_the_same_four_harmonic_corrections_and_keeps_the_original_spatial_contraction
    adm N sameInverse
  obtain ⟨i⟩:=hasInner
  exact ⟨n,mark,W,eOld,o,p,⟨mark.symm i⟩,sep,compact,productRadius,cutRadius,pos,target,source,exactSource,
    write,back,eOld.map_target yt,fw,inv,cut,p1,matchWaves.2.1 p lip,matchWaves.2.2.trans origin⟩

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.c30rTod2_the_same_solved_old_atlas_pays_its_literal_forward_marks_and_harmonic_room_without_reselecting_a_section
