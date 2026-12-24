import C30RTod5EveryPhysicalRimOfTheOriginalClockChoosesItsActualOldTravelCapWithItsOwnFullPureAngularCancellation
import C30RTod5TheBareOriginalExteriorSolvesItsExactLatePhysicalMaximalGraphAndHasAllActualTwoWayTimelikePathsOnEachSameDoubleR2
import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR8
import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem c30rTod5_actual_original_orbit_has_connected_stationary_base_for_its_complete_path_book
    (H:ClassificationInput (M:=M) (S:=S)) :
    IsPreconnected (univ:Set (OrbitSpace H.flow H.outside)) := by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  obtain ⟨_,_,P,Ps,_,_,_⟩:=H.actualSmoothAffineProduct
  have su:Surjective (fun z:H.actualOutsideOpen=>(P z).2):=by
    intro q
    exact ⟨P.symm (0,q),congrArg Prod.snd (P.apply_symm_apply (0,q))⟩
  have h:=isPreconnected_univ.image (fun z:H.actualOutsideOpen=>(P z).2)
    (continuous_snd.comp Ps.continuous).continuousOn
  rw [image_univ,su.range_eq] at h
  exact h

set_option maxHeartbeats 0 in
/-- The original compact comparison problem at level one is not
supplied as external data. The original marked exterior chooses its
own four physical rims once, fits its original reference clock and
solves the maximal equation on every sufficiently late actual filled
double of that same synthetic extension of its own exterior. -/
theorem c30rTod5_the_bare_original_old_maximal_filling_sequence_keeps_its_actual_continuous_angles_with_their_own_densitized_pure_cap_cancellation
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ):
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let Idx:=Option I
      let Ang:=C30RTod5SharpRimAngle Y
      let Nov:=C30RTod5SharpRimVectorModel (I:=I)
      ∃ fin:Finite I,
      letI:Finite I:=fin
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q Idx)
        (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)
        (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
        (κ:I→ℝ)(p₀:Bool×Q)(j₀:(Σ j:Idx,Ang j)),
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
          adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
          0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
        N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        (∀i,C.depth i=fun q=>(B.log i q).1) ∧ (∀i,C.start i≤a i) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
        letI (i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
          (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
        (∀i,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
          (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i)) ∧
        (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        (∀s y,G.Γ none s y=1 ∧ G.γ none s y=
          @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
          G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
        (let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
         let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
         ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm) ∧
        ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
          let K₀:=c30rTod5SameOriginalCut B.log h
          let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
          let b (n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
          let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
          (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
          (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧
          ∀ᶠ n in atTop,C30RTod5TheActualOldSolvedPhysicalCutRetainsEachPowerBarrierOnItsOwnExactCapAndSwitchScale
            N Qe B L (b n) (c n) κ G p₀ j₀ q₀ := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J₀,pc,phys,strong,zero,matched⟩:=
    c30rTod5_the_bare_original_exterior_pays_one_complete_actual_matched_roster_whose_four_models_keep_their_true_angular_actions H core z₀ τ
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  have conn(i:I):IsConnected i.val:=by
    obtain ⟨x,hx⟩:=i.property
    exact hx ▸ ((parts.2.1 x).2.2).1
  letI cp(i:I):CompactSpace (Y i):=by
    obtain ⟨x,hx⟩:=i.property
    exact isCompact_iff_compactSpace.mp (hx ▸ (parts.2.1 x).2.1)
  letI(i:I):Nonempty (Y i):=nonempty_subtype.mpr (conn i).nonempty
  letI(i:I):PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (conn i).isPreconnected
  letI(i:I):SecondCountableTopology (Y i):=by
    letI:ChartedSpace (ℝ×ℝ) (Y i):=(U i).charted
    exact ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=Y i)
  let Ω:Type:=(ℝ×ℝ)
  let y₀:ActualEndUnitSphere:=⟨‖z₀.val‖⁻¹ • z₀.val,by
    have n:0<‖z₀.val‖:=(H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans z₀.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']⟩
  let p₀:Bool×OrbitSpace H.flow H.outside:=(false,H.actualTailQuotient z₀)
  let j₀:(Σ j:Idx,Ang j):=⟨none,ULift.up y₀⟩
  let Witness (i:I)(ch:ChartedSpace Ω (Y i))(N:RestActualOriginalPhysicalEndReceipt H τ)(l κ:ℝ):
      letI:=ch
      ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i),C30RTod5ActualCommonCapAngularPhase X→
        (Y i→OpenPartialHomeomorph (Y i) Ω)→Prop :=
    letI:=ch
    fun X phase θ=>C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i (U i).chart l κ X phase θ ∧
      C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X
  have chooseExact(i:I)(N:RestActualOriginalPhysicalEndReceipt H τ)(l:ℝ)(late:(U i).cut≤l)
      (read:∀s>l,∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y):
        letI:ChartedSpace Ω (Y i):=(U i).charted
        ∃ (κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:Y i→OpenPartialHomeomorph (Y i) Ω),
          0≤κ ∧ Witness i (U i).charted N l κ X phase θ ∧
            (∀j,j∈(θ j).source) ∧
            (∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j) (θ j).source) ∧
            (∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j).symm (θ j).target):=by
    letI:ChartedSpace Ω (Y i):=(U i).charted
    obtain ⟨κ,X,phase,θ,μ,w,α,t,ts,ti⟩:=
      c30rTod5_every_physical_rim_of_this_one_matched_clock_chooses_its_actual_old_travel_cap_and_its_pure_cap_cancellation_in_the_same_receiving_angles
        adm N Qe R P i (D i) (e i) (U i) (J₀ i) (pc i) (strong i) l late read
    exact ⟨κ,X,phase,θ,μ,⟨w,α⟩,t,ts,ti⟩
  obtain ⟨C,N,T,eAF,k,r,B,a,L,κ,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,polar,logs,zeroN,rooms,depth,late,man,dom,
    X,phase,G,tests,out,ins,installed⟩:=
    c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_with_its_literal_original_end_depth_early_bound_and_the_same_comparison_atlases
      adm U J₀ zero matched Witness chooseExact Qe p₀ j₀ (ULift.up y₀) (c30rTod5_actual_original_orbit_has_connected_stationary_base_for_its_complete_path_book H)
  have apart:Pairwise (Disjoint on (fun i:Idx=>(B.log i).source)):=by
    intro i j hij
    change Disjoint (B.log i).source (B.log j).source
    rw [←rooms i,←rooms j]
    exact C.separate i j hij
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  letI(i:Idx):Nonempty (Ang i):=by
    cases i with
    | none=>exact ⟨ULift.up y₀⟩
    | some i=>exact nonempty_subtype.mpr (conn i).nonempty
  letI(i:Idx):CompactSpace (Ang i):=by cases i <;> infer_instance
  have owns(i:I):C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
      (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i)):=by
    rw [(logs i).1]
    exact (tests i).1
  have oldSolved:=c30rTod5_the_native_old_maximal_solver_keeps_the_actual_physical_radius_and_every_cap_and_switch_field_on_each_unchanged_late_counted_double
    N Qe C B a L k eAF r rp AF rad src rd dom apart κ p₀ j₀ y₀
    polar.1 polar.2 man (fun _=>inferInstance) (fun _=>inferInstance)
    X phase G out ins installed owns
  exact ⟨Qe,adm,R,oe,ae,be,te,lip,d0,inferInstance,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,rooms,depth,late,dom,X,phase,G,owns,(fun i=>(tests i).2),ins,out,polar,oldSolved⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_bare_original_old_maximal_filling_sequence_keeps_its_actual_continuous_angles_with_their_own_densitized_pure_cap_cancellation
