import C30RSeatSpin.OriginalPhysicalTheSameMeasuredZeroGaussBookAndItsImprovedSpinRecognizeKerrNewmanWithoutChoosingAnotherOriginalAtlasR2
import C30RSeatSpin.OriginalUnitZeroGaussBranchRecognizesMPAndPaysItsOwnStaticCountR2
import TOD2_C30R_ACTUAL_THE_TRUE_CLOSED_CORE_OF_THE_OPEN_ORIGINAL_ENDS_GIVES_THE_OLD_MAXIMAL_GRAPH_ITS_OWN_UNIT_NORMAL_MASS_AND_BOTH_SIGNED_CHARGES_M423
import TOD2_C30R_ACTUAL_THE_SAME_GENUINE_NAMED_INNER_END_PAYS_THE_INWARD_LAPSE_LIMIT_AND_THE_SAME_DIRAC_SEQUENCE_BOTH_ZERO_PRICE_AND_IMPROVED_ORIGINAL_SPINORS_M427_R3

/-! Both forward alternatives are now consumers of the single actual
measured Dirac equality. The old maximal graph and its original named
closed-core ends supply the physical old observer, positive ADM mass,
and the required true small-lapse sequence into the same final graph.
The existing original MP and Kerr–Newman theorems retain the same
Gauss charts, signed original Maxwell data and physical spacetime. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix MeasureTheory Tod4 RestHarmonic PairedGeometry SpinEnd SpinClifford
  ChartCovariance StationaryRicci StationaryRotation StationaryTransform SpatialChartCovariance KNConverse SwitchedFlux
open EMClassification.PairedFlux EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 14500000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_measured_Dirac_equality_and_actual_closed_core_of_the_old_maximal_slice_give_both_branches_of_the_original_forward_classification
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k₀ : ℕ} {u₀ : Q→ℝ} {eOld : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D u₀ eOld) (tag : Ka.hasNativeWindows)
    (cut : ∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends₀ : RestMassActualFinitePhysicalGraphEndsWithClosedCore Ka (Fin k₀))
    (R : letI : T2Space M := H.hausdorff
         letI : SecondCountableTopology M := H.secondCountable
         letI : MeasurableSpace M := borel M
         letI : BorelSpace M := ⟨rfl⟩
         OriginalC30RSignedDegreeSection H)
    (pADM : NNReal) (pAD : pADM<1) (lip : LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
    (σ : Q→H.actualOutsideOpen) (hs : ∀q,H.actualOrbitProjection (σ q)=q)
    (ν : (q : Q)→TVec (σ q).val)
    (C : ActualSpatialMetricAtlas Q) (o : Q)
    (view : C.chart o=eOld ∨ C.chart o=knActualReflectedPhysicalOrbitChart eOld)
    (orient : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (rOld : ℝ) (oldTarget : eOld.target={x | rOld<‖x‖})
    (I : Fin k₀→OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (start lo : Fin k₀→ℝ) (st : ∀i,lo i<start i)
    (It : ∀i,(I i).target=Ioi (lo i) ×ˢ (univ : Set ActualEndUnitSphere))
    (sameLabel : ∀i,(I i).source⊆(ends₀.P i).U)
    (Iclosed : ∀i,IsClosed {q|q∈(I i).source ∧ start i≤(I i q).1})
    (realLabel : ∀i,∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (ends₀.P i) n,
      q∈(I i).source ∧ start i≤(I i q).1)
    (θ : ℝ) {t Scal : Q→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t Scal E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (physical : ∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q
      (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (zero : ∀q,defectQuadratic (G.S q)=0) (bound : ∃B:ℝ,0≤B ∧ ∀q,|Scal q|≤B)
    (spin : ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q)) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p := knActualPhysicalOriginalRadialPotential H D
    let u := fun q=>Real.log (p q+N q)
    let s := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β := Real.sqrt (Complex.normSq charge)
    ContMDiff CutModel RModel ∞ u₀ →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀w:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q w)=0) →
    (∀q,0<N q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q,(G.S q).p=p q) → (∀q,(G.S q).n=N q) →
    (∀a b x,x∈(C.chart a).source∩(C.chart b).source→ContDiffAt ℝ ∞ (C.transition a b) (C.chart a x)) →
    (∀i (ε:ℝ),0<ε→∃n,∀x∈knActualTrueOpenPhysicalInnerTail (ends₀.P i) n,N x<ε) →
    ∃ d : ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:Fin k₀,True) ∧
        ∃k:KNParameters,k.mass=D.sameADMMass ∧ k.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
          (k.degenerate↔d=0) ∧ k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
          MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
      ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
        ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
          (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
      ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro κ met N p u s far Qe Qm charge β oldSmooth phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions low
  let σo:=fun q=>D.product (u₀ q,q)
  let Inn:=fun i=>knActualTrueOpenPhysicalInnerTail (ends₀.P i)
  let Out:=knActualTrueOpenOriginalOuterTail eOld (max Ka.late.R D.productRadius)
  obtain ⟨os,_so,⟨n,un,normal,_ortho⟩,inh,mass,td,od,opened,_openOut,lives,disj,core,high,_phaseGiven⟩:=
    kn_actual_the_real_old_maximal_graph_with_its_genuine_open_inner_ends_and_closed_compact_cores_supplies_the_same_strict_old_lapse_and_physical_end_and_charge_book H D Ka tag cut ends₀ oldSmooth
  obtain ⟨i⟩:=inh
  obtain ⟨inner,_,_,_,limits⟩:=
    kn_actual_one_named_original_inner_collar_supplies_its_own_escaping_zero_lapse_sequence_without_any_connectedness_of_the_individual_tails H D Ka ends₀ i
  have trace:=limits N (fun q=>(np q).le) (low i)
  have sc:D.cutRadius<s:=(le_max_left D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right D.cutRadius (0:ℝ)).trans_lt (lt_add_one _)
  obtain ⟨_,d,dn,rad,jets,kn⟩:=
    the_actual_measured_zero_Gauss_book_and_its_same_improved_spinors_supply_the_original_harmonic_log_and_recognize_the_non_MP_spacetime_without_reselecting_any_native_chart_or_physical_field
      H D mass s sc sp pADM pAD lip Inn Out td od opened lives disj core high σo σ os hs n un
      (fun q=>(normal q).2) ν C orient θ G G₁ physical zero bound spin
      phase unit orth np ss spacelike ce ci cm pr nr inner trace low
  have mpRead (no : ¬(1-β^2-d^2≠0 ∨ 0<d)) :
      ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
        (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H := by
    letI : T2Space M := H.hausdorff
    letI : SecondCountableTopology M := H.secondCountable
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    have dz:d=0:=le_antisymm (le_of_not_gt fun h=>no (Or.inr h)) dn
    have dz₂:d^2=0:=by rw [dz]; norm_num
    have betaEq:β^2=Complex.normSq charge:=Real.sq_sqrt (Complex.normSq_nonneg charge)
    have eq₀:1-β^2-d^2=0:=by by_contra h; exact no (Or.inl h)
    have unCharge:Complex.normSq charge=1:=by
      rw [dz₂,sub_zero,betaEq] at eq₀
      exact (sub_eq_zero.mp eq₀).symm
    let po:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    let N₁:=fun q=>(G.S q).n
    let ht:=fun q=>Real.log (po q+N₁ q)
    have pe:po=p:=
      (kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H D σ hs mass).1
    have ne:N₁=N:=funext nr
    have hte:ht=u:=by unfold ht u; rw [pe,ne]
    have rd(q:Q):po q^2-(N₁ q)^2=0 ∧ 0<po q ∧ 0<N₁ q:=by
      rw [pe,ne]
      exact ⟨(rad q).1.trans dz₂,(rad q).2,np q⟩
    have pressure(q:Q):(G.S q).p=po q:=(pr q).trans (congrFun pe q).symm
    have jets₁(q:Q)(y:SpaceModel)(hy:y∈(C.chart q).target):
        HasFDerivAt (ht∘(C.chart q).symm)
          ((N₁ ((C.chart q).symm y))⁻¹ • fderiv ℝ (po∘(C.chart q).symm) y) y ∧
        actualRecoveryDensityLaplace (C.metric q) (ht∘(C.chart q).symm) y=0:=by
      rw [hte,pe,ne]
      exact jets q y hy
    have spinEq:(fun q=>Real.log ((G.S q).p+(G.S q).n))=ht:=by
      funext q
      change Real.log ((G.S q).p+(G.S q).n)=Real.log (po q+(G.S q).n)
      rw [pressure q]
    have spin₁:∀q,Nonempty (ActualLocalImprovedLimitAtPoint C ht q):=spinEq ▸ spin
    have gram:=(kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
      H D σ C ss ce ci spacelike cm).2
    let R₀ := max (max Ka.late.R D.productRadius) 0+1
    have later:max Ka.late.R D.productRadius<R₀:=(le_max_left _ _).trans_lt (lt_add_one _)
    have Rpos:0≤R₀:=(le_max_right _ _).trans (lt_add_one _).le
    exact kn_actual_the_original_unit_charge_zero_Gauss_branch_pays_its_own_actual_end_count_and_recognizes_the_same_MP_spacetime_without_any_mixed_count_or_optical_limit_input
      H D Ka tag cut ends₀ R σ hs C o view orient R₀ later Rpos rOld oldTarget I start lo st It sameLabel Iclosed realLabel
      θ pADM pAD lip G G₁.K oldSmooth physical pressure zero rd unCharge phase ss ce ci oldInv cm G₁.nSmooth jets₁
      transitions (fun q y hy=>(gram q y hy).1) (fun q y hy=>(gram q y hy).2) spin₁
  refine ⟨d,dn,rad,kn,mpRead,?_⟩
  by_cases h : 1-β^2-d^2≠0 ∨ 0<d
  · obtain ⟨_,_,_,_,_,_,_,_,done⟩:=kn h
    exact done
  · obtain ⟨_,_,_,_,_,done⟩:=mpRead h
    exact done

#print axioms the_same_measured_Dirac_equality_and_actual_closed_core_of_the_old_maximal_slice_give_both_branches_of_the_original_forward_classification
end
end EMClassification.Tod3.Recovery

