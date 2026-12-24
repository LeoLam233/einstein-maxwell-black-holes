import C30RSeatSpin.OriginalPhysicalTheSameIntrinsicOldCutoffsAndActualCountedEndsJoinTheMeasuredDiracEqualityToBothOriginalModelsR2
import C30RSeatSpin.OriginalPhysicalTheSameCountedClockAndOldIntrinsicGraphsPayAllForwardEndDataAndTheOriginalPositiveMassBeforeTheDiracArgument

/-! Start from one true old section and one true final section in the
same actual normalized room family. The original late compact core,
the original angular labels, the actual stationary time, and the
physical inner sphere inverse are produced inside the forward theorem.
The sole remaining end inputs are the actual geometric cutoff energies
of the old graph and the actual small lapse of the final graph. -/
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

theorem the_original_two_measured_sections_on_the_same_genuine_matched_clock_give_the_actual_Kerr_Newman_or_MP_model_after_paying_only_their_physical_end_prices
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k₀ : ℕ} {u₀ : Q→ℝ} {eOld : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D u₀ eOld) (tag : Ka.hasNativeWindows)
    (cut : ∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R : OriginalC30RSignedDegreeSection H) (mark : Fin k₀≃edgeComponents R.sectionSet)
    (material : ∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (Cclock : ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (W : ∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (material i) Cclock Ka.atlas)
    (b : ℝ) (bp : 0<b) (oldTarget : eOld.target={x | b<‖x‖})
    (Oroom : (Cclock.room none:Set Q)=eOld.source)
    (Odepth : ∀q∈eOld.source,Cclock.depth none q=Real.log ‖eOld q‖)
    (oldPrice : letI : MeasurableSpace Q := borel _
      letI : BorelSpace Q := ⟨rfl⟩
      letI : Nonempty Q := ⟨Ka.p⟩
      letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
      ∀i,RestMassActualOriginalInnerCutoffPrice (W i).P Ka.N)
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
  obtain ⟨ends,sameP,markRoom,markDeep,materialRead,_,_,_⟩ :=
    the_same_native_form_of_the_actual_old_maximal_graph_and_its_fixed_marked_clock_roster_supply_every_original_inner_identification_and_the_positive_mass_needed_by_the_two_forward_branches
      D Ka tag cut R mark material Cclock W b bp oldTarget Oroom Odepth oldPrice oldSmooth
  have lowOld (i : Fin k₀) (ε : ℝ) (ep : 0<ε) :
      ∃n,∀q∈knActualTrueOpenPhysicalInnerTail (ends.P i) n,N q<ε := by
    obtain ⟨d,price⟩ := low (mark i) ε ep
    obtain ⟨n,hn⟩ := exists_nat_gt (d-(ends.P i).base)
    refine ⟨n,?_⟩
    intro q h
    have qE : q∈(ends.P i).U := h.1
    rw [sameP i,(W (mark i)).room] at qE
    have level : d<Cclock.depth (some (mark i)) q := by
      rw [←(W (mark i)).depth,←sameP i]
      have hn' : (ends.P i).base+(n:ℝ)<(ends.P i).σ q := h.2
      linarith only [hn,hn']
    exact (le_abs_self _).trans_lt (price q qE.1 level.le)
  exact the_same_actual_intrinsic_old_cutoffs_and_counted_original_end_products_take_the_measured_Dirac_equality_to_both_original_physical_model_branches
    D Ka tag cut ends R pADM pAD lip σ hs ν C o view orient b oldTarget
    (fun i=>(W (mark i)).I) (fun i=>(W (mark i)).start) (fun i=>(W (mark i)).lo)
    (fun i=>(W (mark i)).late) (fun i=>(W (mark i)).target) markRoom (fun i=>(W (mark i)).closed)
    markDeep mark (fun i=>material (mark i)) (fun i=>(W (mark i)).angle) materialRead
    θ G G₁ physical zero bound spin oldSmooth phase unit orth np ss spacelike ce ci oldInv cm pr nr transitions lowOld

#print axioms the_original_two_measured_sections_on_the_same_genuine_matched_clock_give_the_actual_Kerr_Newman_or_MP_model_after_paying_only_their_physical_end_prices
end
end EMClassification.Tod3.Recovery
