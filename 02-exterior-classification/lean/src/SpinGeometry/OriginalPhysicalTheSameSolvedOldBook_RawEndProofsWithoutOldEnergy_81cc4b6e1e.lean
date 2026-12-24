import C30RSeatSpin.OriginalPhysicalTheSameActualOldObserverAndRawTailsRecognizeBothOriginalModelsWithoutOldCutoffEnergiesR2
import C30RSeatSpin.OriginalPhysicalTheSameLiteralCountedSphericalWriterPaysItsTwoActualLapseTracesFromOneNormalizedCofinalBookR4
import C30RSeatSpin.OriginalPhysicalTheSameCountedClockAndItsTwoMeasuredActualSectionsGiveBothForwardModelsWithNoExtraneousEndBook

/-! The old mass and strict lapse are already established on the same
solved maximal graph. Restricting the true harmonic Cartesian reader to
the exact outer log room preserves its cofinal cuts at every late
integer depth, even though the old Jacobi book itself keeps the wider
chart. The final lapse on the normalized room transfers to its same
raw material sphere without identifying their two depth functions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix MeasureTheory Tod4 RestHarmonic PairedGeometry SpinEnd SpinClifford
  ChartCovariance StationaryRicci StationaryRotation StationaryTransform SpatialChartCovariance KNConverse SwitchedFlux
open EMClassification.PairedFlux EMClassification.C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 14500000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_old_measured_ADM_section_and_its_actual_raw_end_roster_use_the_measured_final_section_to_recognize_either_model_without_an_old_energy_price
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k₀ : ℕ} {u₀ : Q→ℝ} {k eOld : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D u₀ k) (tag : Ka.hasNativeWindows)
    (mass : 0<D.sameADMMass) (hasInner : Nonempty (Fin k₀))
    (subunit : ∀q,0<Ka.N q ∧ Ka.N q<1)
    (cut : ∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R : OriginalC30RSignedDegreeSection H) (mark : Fin k₀≃edgeComponents R.sectionSet)
    (material : ∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (Cclock : ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (W : ∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (material i) Cclock Ka.atlas)
    (b : ℝ) (bp : 0<b) (oldTarget : eOld.target={x | b<‖x‖})
    (read : (eOld:Q→SpaceModel)=(k:Q→SpaceModel))
    (src : eOld.source={q|q∈k.source ∧ b<‖k q‖})
    (sep : Pairwise (fun i j:Fin k₀=>Disjoint (W (mark i)).I.source (W (mark j)).I.source))
    (common : let T : Option (Fin k₀)→ℕ→Set Q := fun
      | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
      | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
      ∀ᶠ j in atTop,IsCompact (⋃i,T i j)ᶜ)
    (pADM : NNReal) (pAD : pADM<1) (lip : LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement D.u))
    (σ : Q→H.actualOutsideOpen) (hs : ∀q,H.actualOrbitProjection (σ q)=q)
    (ν : (q : Q)→TVec (σ q).val)
    (C : ActualSpatialMetricAtlas Q) (o : Q)
    (view : C.chart o=eOld ∨ C.chart o=knActualReflectedPhysicalOrbitChart eOld)
    (orient : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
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
    (∀i:edgeComponents R.sectionSet,∀ε:ℝ,0<ε→∃d:ℝ,∀x∈(Cclock.room (some i):Set Q),
      d≤Cclock.depth (some i) x→|N x|<ε) →
    ∃ d : ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:Fin k₀,True) ∧
        ∃k:KNParameters,k.mass=D.sameADMMass ∧ k.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
          (k.degenerate↔d=0) ∧ k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
          MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
      ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
        ∃(P:MPCenters k₀) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
          (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
      ExteriorClassificationConclusion H := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro κ met N p u s far Qe Qm charge β oldSmooth phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions low
  let T (e : OpenPartialHomeomorph Q SpaceModel) : Option (Fin k₀)→ℕ→Set Q := fun
    | none,j=>{q|q∈e.source ∧ Real.exp (j:ℝ)<‖e q‖}
    | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
  have coreK : ∀ᶠ j in atTop,IsCompact (⋃i,T k i j)ᶜ := common
  have big : ∀ᶠ j : ℕ in atTop,b≤Real.exp (j:ℝ) := by
    obtain ⟨n,hn⟩:=exists_nat_gt (Real.log b)
    filter_upwards [eventually_ge_atTop n] with j hj
    have hj' : Real.log b≤(j:ℝ) := hn.le.trans (Nat.cast_le.mpr hj)
    have E := Real.exp_le_exp.mpr hj'
    rwa [Real.exp_log bp] at E
  have coreE : ∀ᶠ j in atTop,IsCompact (⋃i,T eOld i j)ᶜ := by
    filter_upwards [coreK,big] with j hj jb
    have same (i:Option (Fin k₀)) : T eOld i j=T k i j := by
      cases i with
      | none =>
        change {q:Q|q∈eOld.source ∧ Real.exp (j:ℝ)<‖eOld q‖}=
          {q:Q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
        simp only [src,read]
        ext q
        exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,jb.trans_lt h.2⟩,h.2⟩⟩
      | some i => rfl
    have e : (⋃i,T eOld i j)=(⋃i,T k i j) :=
      congrArg (fun A : Option (Fin k₀)→Set Q=>⋃i,A i) (funext same)
    rw [e]
    exact hj
  have coreEq (T₁:Option (Fin k₀)→ℕ→Set Q) (h:∀i j,T₁ i j=T eOld i j) :
      ∀ᶠ j in atTop,IsCompact (⋃i,T₁ i j)ᶜ := by
    rw [show T₁=T eOld from funext fun i=>funext (h i)]
    exact coreE
  have oldNormal : ∃ n:(q:Q)→TVec (D.product (u₀ q,q)).val,
      (∀q,H.g (D.product (u₀ q,q)).val (n q) (n q)= -1) ∧
      (∀q,-H.g (D.product (u₀ q,q)).val (D.a⁻¹ • H.T (D.product (u₀ q,q)).val) (n q)∈Ioo (0:ℝ) 1) := by
    obtain ⟨n,nu,nl,_⟩ :=
      kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section
        H D Ka tag oldSmooth
    refine ⟨n,nu,fun q=>?_⟩
    rw [nl q]
    exact subunit q
  have lowRaw (i : Fin k₀) (ε : ℝ) (ep : 0<ε) :
      ∃d:ℝ,∀q∈(W (mark i)).I.source,d<((W (mark i)).I q).1→N q<ε := by
    obtain ⟨d,price⟩ := low (mark i) ε ep
    obtain ⟨b,read⟩ :=
      the_same_actual_marked_raw_spherical_product_is_later_than_every_normalized_depth_by_its_own_connected_escape_and_the_original_compact_band
        R (mark i) (material (mark i)) Cclock Ka.atlas (W (mark i)) d
    refine ⟨b,fun q h hq=>?_⟩
    obtain ⟨room,level⟩ := read q h hq
    exact (le_abs_self _).trans_lt (price q room level.le)
  exact the_same_positive_ADM_mass_old_unit_observer_and_literal_raw_spherical_tails_pay_both_original_classification_branches_without_old_cutoff_energies
    D mass hasInner cut R pADM pAD lip σ hs ν C o view orient b oldTarget
    (fun i=>(W (mark i)).I) (fun i=>(W (mark i)).start) (fun i=>(W (mark i)).lo)
    (fun i=>(W (mark i)).late) (fun i=>(W (mark i)).target) sep (fun i=>(W (mark i)).closed)
    (by apply coreEq; intro i j; cases i <;> rfl)
    mark (fun i=>material (mark i)) (fun i=>(W (mark i)).angle) (fun i=>(W (mark i)).material)
    θ G G₁ physical zero bound spin oldNormal phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions lowRaw

#print axioms the_same_old_measured_ADM_section_and_its_actual_raw_end_roster_use_the_measured_final_section_to_recognize_either_model_without_an_old_energy_price
end
end EMClassification.Tod3.Recovery

