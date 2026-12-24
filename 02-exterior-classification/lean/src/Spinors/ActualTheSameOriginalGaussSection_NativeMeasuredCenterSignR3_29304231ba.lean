import TOD2_FORWARD_KN_ACTUAL_TWO_REAL_C30R_SECTIONS_WITH_THEIR_OWN_TRUE_NORMAL_MAXIMALITY_AND_CONTACT_BOUND_CONSTRUCT_ONE_FULL_UNREFLECTED_PAIRED_DIRAC_GEOMETRY_AND_ACTUAL_KILLING_DERIVATIVES_M177
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_NORMALIZED_STATIONARY_SECTION_AND_ITS_ORIGINAL_CHARTS_OWN_THE_FULL_RANK_FOR_THE_KOMAR_HODGE_SIGN_AND_EVERY_SP_H45A007F96F_M106
import TOD2_FORWARD_KN_ACTUAL_THE_IDENTICAL_POSITIVELY_MARKED_NATIVE_GRAPH_HAS_THE_ORIGINAL_METRIC_ALL_ANGULAR_CURVATURE_AND_ELECTRIC_SLOTS_THE_TRUE__HE5177DCCFF_M112
import integration_tod3.RestActualNativeSectionKomarBook
import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet

/-! The spin orientation used by the actual native paired Gauss book is
the sign of its own original Komar book on the same two real sections.
The normals and Hodge sign belong to the original spacetime. Only the
original marked center needs positive sign; other chart points retain
their true locally constant sign. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford RestHarmonic Recovery StationaryRicci
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_spin_the_same_original_Gauss_section_itself_constructs_its_oriented_Komar_book_with_the_literal_Gauss_coframe_sign_at_every_marked_center
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os : ∀q,H.actualOrbitProjection (σo q)=q) (hs : ∀q,H.actualOrbitProjection (σ q)=q)
    (n : (q : OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un : ∀q,H.g (σo q).val (n q) (n q)= -1)
    (la : ∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (P : RestActualNativeSection C H.outside)
    (pl : P.lift=fun q=>(σ q).val) (θ : ℝ)
    (orient : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    {t R : OrbitSpace H.flow H.outside→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (gs : ∀q,G.sigma q=1) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    ∃ o : RestActualSpatialClosedOrientedTwo C,
      (∀ q y,o.sign q y=restMassActualNativeSectionPointSign H D.orientation (P.lift∘(C.chart q).symm) y) ∧
      (∀ q y,y∈(C.chart q).target → o.sign q y*o.sign q y=1) ∧
      ∀ q,o.sign q (C.chart q q)=G.sigma q := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro κ ss ec ei cm
  have transverse :=
    (kn_actual_on_every_actual_original_orbit_chart_the_normalized_clock_section_itself_pays_full_ambient_frame_rank_for_its_own_Komar_orientation_and_identifies_all_original_thin_tensor_slots_without_an_independent_rank_input H D σ hs C ss ec ei).2.1
  have rank (q : OrbitSpace H.flow H.outside) (y : SpaceModel) (hy : y∈(C.chart q).target) :
      let w := P.lift ∘ (C.chart q).symm
      (restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0 := by
    change (restMassActualNativeSectionAmbientFrame H (P.lift∘(C.chart q).symm)
      (P.lift ((C.chart q).symm y)) y).det≠0
    rw [pl]
    exact transverse q y hy
  let o := P.originalCorrectedKomarBook D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank
  refine ⟨o,(fun _ _=>rfl),?_,?_⟩
  · intro q y hy
    let w := P.lift∘(C.chart q).symm
    let a := w y
    let j := extChartAt STModel a
    let s := D.orientation.sign a (j a)
    let d := restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H w a y).det
    have jt : j a∈j.target := j.map_source (mem_extChartAt_source a)
    have inf : j.symm (j a)∈H.outside := by
      rw [j.left_inv (mem_extChartAt_source a)]
      exact P.image (mem_univ _)
    have S : s*s=1 := by
      rcases D.orientation.sign_unit a (j a) jt inf with h|h
      · change D.orientation.sign a (j a)*D.orientation.sign a (j a)=1
        rw [h,one_mul]
      · change D.orientation.sign a (j a)*D.orientation.sign a (j a)=1
        rw [h]
        norm_num
    have C : d*d=1 := rest_mass_actual_det_orientation_squared (rank q y hy)
    change (s*d)*(s*d)=1
    calc
      _ = (s*s)*(d*d) := by ring
      _ = 1 := by rw [S,C,mul_one]
  · intro q
    obtain ⟨_,_,_,_,_,_,_,sign,_⟩ :=
      kn_actual_the_positively_marked_source_chart_of_the_same_genuine_horizontal_section_registers_every_original_native_metric_curvature_electric_and_Killing_row_and_the_native_Hodge_orientation_on_the_identical_room_from_both_true_sections
        H D σo σ os hs n un la C q θ ss (ec q) (ei q) (orient q) (cm q)
    change restMassActualNativeSectionPointSign H D.orientation (P.lift∘(C.chart q).symm) (C.chart q q)=G.sigma q
    rw [pl,gs q]
    exact sign.self_of_nhds

#print axioms actual_spin_the_same_original_Gauss_section_itself_constructs_its_oriented_Komar_book_with_the_literal_Gauss_coframe_sign_at_every_marked_center
end
end EMClassification.Tod3.SpinEnd
