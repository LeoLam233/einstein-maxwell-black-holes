import C30RTod6OnEveryTrueCompactTimelikeOuterSphereAllContactControlledSharpGraphsBoundTheirOwnNormalizedKillingObserverEvenAsTheParameterAndAnyHeightVaryToZero
import C30RTod5EveryLateTrueHarmonicOuterRimContainsOneActualOriginalTimelikeReferenceOrbitOnItsOwnClosedCutR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


/-- First choose only one genuine harmonic sphere of the original exterior (in fact any sufficiently far fixed depth works). Every one of its angles belongs to the same original retained cut. Its one true compactness and the stationary exterior then give two strictly positive constants for all graph heights and every sharp parameter near zero. -/
theorem c30rTod6_every_sufficiently_far_genuine_harmonic_sphere_in_the_actual_original_cap_roster_itself_pays_its_sharp_Killing_angle_before_choosing_any_positive_parameter_band_or_filling_root
    {I:Type*}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)(eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (b floor:ℝ)(native:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF b)
    (logRead:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(i₀:I)
    (openFar:(e i₀).source=eAF.source)(readFar:∀q,(e i₀ q).1=(eAF q).1)
    (away:Pairwise (Disjoint on (fun i=>(e i).source)))
    (gap:∀q:C30RBase H,c30rOldKillingNormAtBase N q<1):
    ∃b₀>floor,∀h:I→ℝ,b₀<h i₀→
      let v:ActualEndUnitSphere→C30RBase H:=fun A=>k.symm (Real.exp (h i₀) • A.val)
      IsCompact (Set.range v) ∧ (∀A,v A∈(e i₀).source ∧ (e i₀ (v A)).1=h i₀ ∧ v A∈c30rTod5SameOriginalCut e h) ∧
      ∃β>0,∃C>0,∀p∈Set.range v,∀s∈Icc (0:ℝ) (1/2),∀u:C30RBase H→ℝ,
      let w:=c30rNativeHeight H u p
      let y:=c30rModelCenter H p
      let z:=c30rHeightPoint w y
      let G:=c30rGSharpFromOriginal N Q p s
      let h:=c30rHeightSlope w
      let P:=stationaryGraphPressure G h z
      let L:=c30rSourceL N Q p s z
      let x:=c30rSourceRoom N p z
      let B:=c30rGlobalSharpTensor Q s x
      let T:=H.T x
      let ν:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G h z)
      let W:=(Real.sqrt (-(B T T)))⁻¹ • T
      β≤-(B T T) ∧ (DifferentiableAt ℝ w y→0<P→c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L→
        B ν ν= -1 ∧ (∀v:SpaceModel,B ν (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p w) y v)=0) ∧
        0< -(B ν W) ∧ -(B ν W)≤C):=by
  classical
  obtain ⟨r₂,rf,field⟩:=c30rTod5_the_same_harmonic_outer_rim_locates_a_real_retained_timelike_origin_before_choosing_the_filling
    adm N k eAF b floor native logRead e i₀ openFar readFar away
  obtain ⟨r,rb,_,_,target,_⟩:=native
  let b₀:=max r₂ (Real.log (max b 1))
  refine ⟨b₀,rf.trans_le (le_max_left _ _),?_⟩
  intro h hh v
  let g:ActualEndUnitSphere→SpaceModel:=fun A=>Real.exp (h i₀) • A.val
  have gg(A:ActualEndUnitSphere):‖g A‖=Real.exp (h i₀):=by
    have ha:‖A.val‖=1:=by
      have ak:A.val∈Metric.sphere (0:SpaceModel) 1:=A.property
      simpa only [Metric.mem_sphere,dist_zero_right] using ak
    rw [show g A=Real.exp (h i₀) • A.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),ha,mul_one]
  have high:Real.log (max b 1)<h i₀:=(le_max_right _ _).trans_lt hh
  have goalB:b<Real.exp (h i₀):=calc
    b≤max b 1:=le_max_left _ _
    _=Real.exp (Real.log (max b 1)):=(Real.exp_log (zero_lt_one.trans_le (le_max_right _ _))).symm
    _<Real.exp (h i₀):=Real.exp_lt_exp.mpr high
  have tar(A:ActualEndUnitSphere):g A∈k.target:=by
    rw [target]
    change r<‖g A‖
    rw [gg]
    exact rb.trans goalB
  have gc:Continuous g:=by
    let scale : SpaceModel→L[ℝ]SpaceModel := Real.exp (h i₀) • ContinuousLinearMap.id ℝ SpaceModel
    exact scale.continuous.comp (continuous_subtype_val : Continuous (Subtype.val:ActualEndUnitSphere→SpaceModel))
  have vc:Continuous v:=by
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (k.symm.continuousOn.continuousAt (k.open_target.mem_nhds (tar A))).comp gc.continuousAt
  letI:CompactSpace ActualEndUnitSphere:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) 1)
  have kc:IsCompact (Set.range v):=isCompact_range vc
  have each(A:ActualEndUnitSphere):v A∈(e i₀).source ∧ (e i₀ (v A)).1=h i₀ ∧
      v A∈c30rTod5SameOriginalCut e h ∧ 0<c30rOldKillingNormAtBase N (v A):=by
    obtain ⟨u,U,eq,ins,dep,cuts,tim⟩:=field h ((le_max_left _ _).trans_lt hh) A
    change H.actualOrbitProjection ⟨H.selectedEnd.ι u.val,U⟩=v A at eq
    rw [eq] at ins dep cuts tim
    refine ⟨ins,dep,cuts,?_⟩
    change 0 < -H.g (c30rSourceRoom N (v A) (c30rBaseOrigin H (v A))) _ _
    rw [c30rStationaryBaseEventReallyZero N (v A)]
    exact neg_pos.mpr tim
  exact ⟨kc,fun A=>⟨(each A).1,(each A).2.1,(each A).2.2.1⟩,
    c30rTod6_the_actual_compact_outer_orbit_sphere_itself_pays_a_common_unit_Killing_observer_angle_for_every_original_contact_controlled_graph_down_to_the_zero_parameter
      N Q (Set.range v) kc (fun p hp=>by obtain ⟨A,rfl⟩:=hp;exact ⟨(each A).2.2.2,gap _⟩)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_sufficiently_far_genuine_harmonic_sphere_in_the_actual_original_cap_roster_itself_pays_its_sharp_Killing_angle_before_choosing_any_positive_parameter_band_or_filling_root
