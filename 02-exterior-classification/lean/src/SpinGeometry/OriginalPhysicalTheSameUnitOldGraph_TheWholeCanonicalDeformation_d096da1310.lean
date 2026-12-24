import C30RSeatSpin.OriginalPhysicalTheSameLiteralCountedSphericalWriterPaysItsTwoActualLapseTracesFromOneNormalizedCofinalBookR4
import C30RSeatSpin.OriginalPhysicalTheMeasuredOldGraphAndItsActualCofinalCutAlreadyOpenTheCanonicalDeformationWithNoExtraHorizonOrObserverR2
import C30RSeatSpin.OriginalPhysicalTheSameOldJacobiLapseTracesPayPositiveOriginalADMWithoutInnerCutoffEnergyR3

/-! Take the physical old lapse estimates in the exact normalized rooms of
the fixed old solver. The same ordered raw sphere register pays the one old
positive mass and the strictly subunit lapse needed to start the canonical
deformation. Neither an independent old observer nor an inner cutoff-energy
price is supplied. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.SpinClifford
open C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_actual_unit_old_ADM_graph_starts_the_original_canonical_deformation_once_its_own_normalized_inner_lapse_tends_to_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ) (unit:N.a=1)
    {u:Q→ℝ} {k:OpenPartialHomeomorph Q SpaceModel}
    (Ka:RestMassActualOneGraphNativeADMBook H τ N u k) (tag:Ka.hasNativeWindows)
    (cut:∀y∈k.target,(N.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y))
    (R:OriginalC30RSignedDegreeSection H)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    {n:ℕ} (mark:Fin n≃edgeComponents R.sectionSet)
    (W:∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C Ka.atlas)
    (small:∀i ε,0<ε→∃t:ℝ,∀q∈(C.room (some i):Set Q),t<C.depth (some i) q→Ka.N q<ε) :
    let I:=fun i:Fin n=>(W (mark i)).I
    let T:Option (Fin n)→ℕ→Set Q:=fun
      | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
      | some i,j=>{q|q∈(I i).source ∧ (j:ℝ)<(I i q).1}
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let σ:=fun q=>N.product (u q,q)
    ContMDiff CutModel RModel ∞ u →
    (∀j:ℕ,IsCompact (⋃i,T i j)ᶜ) →
    0<N.sameADMMass ∧ Nonempty (Fin n) ∧
    (∀q,0<Ka.N q ∧ Ka.N q<1) ∧
    (∃ z:(q:Q)→TVec (σ q).val,
      (∀q,H.g (σ q).val (z q) (z q)= -1) ∧
      (∀q,-H.g (σ q).val (H.T (σ q).val) (z q)=Ka.N q) ∧
      ∀q i,H.g (σ q).val (z q)
        (mfderiv NativeSpaceModel STModel ((fun x=>(σ x).val) ∘ (Ka.atlas.chart q).symm)
          ((Ka.atlas.chart q) q) (endUnitAxis i))=0) ∧
    ∀ x∈H.outside,
      let f:=c30rOriginalF H x
      let U:ℂ:=(1-knActualRawPhysicalMarkedErnst H N x)/2
      f<1 ∧ 0<U.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*f) ∧
        (∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U)) := by
  classical
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro I T σ us compact
  have unitSphere:Nonempty ActualEndUnitSphere:=⟨⟨endUnitAxis 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using actual_recovery_end_axis_norm 0⟩⟩
  let lo (i:Fin n):ℝ:=(W (mark i)).lo
  have target (i:Fin n):(I i).target=Ioi (lo i)×ˢ(univ:Set ActualEndUnitSphere):=(W (mark i)).target
  have raw (i:Fin n) (ε:ℝ) (ep:0<ε) : ∃s:ℝ,∀q∈(I i).source,s<(I i q).1→Ka.N q<ε := by
    obtain ⟨t,h⟩:=small (mark i) ε ep
    obtain ⟨s,d⟩:=
      the_same_actual_marked_raw_spherical_product_is_later_than_every_normalized_depth_by_its_own_connected_escape_and_the_original_compact_band
        R (mark i) (D (mark i)) C Ka.atlas (W (mark i)) t
    exact ⟨s,fun q hq hdeep=>h q (d q hq hdeep).1 (d q hq hdeep).2⟩
  have align (J:Option (Fin n)→ℕ→Set Q) (eq:∀i j,J i j=T i j) :
      ∀ᶠ j in atTop,IsCompact (⋃i,J i j)ᶜ := by
    have e : J=T:=funext fun i=>funext (eq i)
    rw [e]
    exact Filter.Eventually.of_forall compact
  have gap:=
    c30rTod5_one_actual_old_native_ADM_graph_and_its_cofinal_original_ends_supply_the_old_unit_observer_and_all_true_positive_ernst_denominators_before_the_deformation
      N unit Ka tag cut (fun _=>unitSphere) I lo target us
      (by apply align; intro i j; cases i <;> rfl) raw
  obtain ⟨i⟩:=gap.1
  have mass:=
    (the_same_original_old_maximal_graph_pays_positive_ADM_mass_and_the_DOC_lapse_gap_from_its_actual_end_traces_without_an_inner_energy_price
      N Ka I lo target i (Classical.choice unitSphere)
      (by apply align; intro i j; cases i <;> rfl) raw).1
  exact ⟨mass,gap⟩

#print axioms the_same_actual_unit_old_ADM_graph_starts_the_original_canonical_deformation_once_its_own_normalized_inner_lapse_tends_to_zero
end
end EMClassification.Tod4
