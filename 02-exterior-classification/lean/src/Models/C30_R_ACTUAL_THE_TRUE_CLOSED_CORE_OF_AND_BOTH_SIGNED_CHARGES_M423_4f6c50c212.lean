import TOD2_C30R_ACTUAL_THE_CLOSED_COMPACT_REMAINDER_OF_THE_GENUINE_OPEN_ENDS_PAYS_ALL_NAMED_TAILS_THE_POSITIVE_OLD_ADM_MASS_AND_THE_ONE_ORIGINAL_DYONIC_PHASE_M420
import TOD2_C30R_ACTUAL_THE_ORIGINAL_MAXIMAL_GRAPH_ADM_BOOK_PUSHES_ITS_OWN_TRUE_UNIT_NORMAL_AND_MEASURED_LAPSE_BACK_TO_THE_SAME_PHYSICAL_SECTION_WITH_ALL_THREE_ANGULAR_AND_RADIAL_COLUMNS_M387_R2

/-! The old maximal slice used to bound the stationary transform is the
same physical slice whose ADM equation supplies its positive mass and
its strict lapse bound. Do not reselect an old normal or identify the old
lapse with the later horizontal lapse. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_real_old_maximal_graph_with_its_genuine_open_inner_ends_and_closed_compact_cores_supplies_the_same_strict_old_lapse_and_physical_end_and_charge_book
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k : ℕ} {u : OrbitSpace H.flow H.outside→ℝ} {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends : RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let σ := fun q=>D.product (u q,q)
    let κ := fun q=>(σ q).val
    let Inn := fun i=>knActualTrueOpenPhysicalInnerTail (ends.P i)
    let Out := knActualTrueOpenOriginalOuterTail e (max K.late.R D.productRadius)
    let r := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let C := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    ContMDiff CutModel RModel ∞ u →
    (∀q,H.actualOrbitProjection (σ q)=q) ∧ ContMDiff CutModel STModel ∞ σ ∧
    (∃ n:(q:OrbitSpace H.flow H.outside)→TVec (κ q),
      (∀q,H.g (κ q) (n q) (n q)= -1) ∧
      (∀q,-H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q)=K.N q ∧
        -(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))∈Ioo (0:ℝ) 1) ∧
      ∀q i,H.g (κ q) (n q) (mfderiv NativeSpaceModel STModel (κ∘(K.atlas.chart q).symm)
        ((K.atlas.chart q) q) (endUnitAxis i))=0) ∧
    Nonempty (Fin k) ∧ 0<D.sameADMMass ∧
    (∀i,Antitone (Inn i)) ∧ Antitone Out ∧ (∀i n,IsOpen (Inn i n)) ∧ (∀n,IsOpen (Out n)) ∧
    (∀i n,(Inn i n).Nonempty) ∧ (∀i j,i≠j→∀n,Disjoint (Inn i n) (Inn j n)) ∧
    (∀n,IsCompact ((⋃i,Inn i n)∪Out n)ᶜ) ∧
    (∀z:ℝ,∃n,∀q∈Out n,z<knActualPhysicalOriginalRadialPotential H D q) ∧
    ∃θ:ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase C ∧
      Qe=D.sameADMMass*Real.sqrt (Complex.normSq C)*Real.cos θ ∧
      Qm=D.sameADMMass*Real.sqrt (Complex.normSq C)*Real.sin θ := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro σ κ Inn Out r far Qe Qm C ud
  obtain ⟨inh,mp,native,tradeI,tradeO,openI,openO,lives,dis,core,high,phase⟩ :=
    kn_actual_the_original_open_end_decomposition_with_closed_compact_remainders_gives_all_named_tails_the_positive_original_ADM_mass_and_the_same_physical_charge_phase H D K tag cut ends ud
  obtain ⟨n,unit,lapse,orth⟩ :=
    kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section H D K tag ud
  refine ⟨fun q=>D.orbit _ _,D.productSmooth.comp (ud.prodMk contMDiff_id),
    ⟨n,unit,?_,orth⟩,inh,mp,tradeI,tradeO,openI,openO,lives,dis,core,high,phase⟩
  intro q
  exact ⟨lapse q,(lapse q).symm ▸ native q⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_old_maximal_graph_with_its_genuine_open_inner_ends_and_closed_compact_cores_supplies_the_same_strict_old_lapse_and_physical_end_and_charge_book
