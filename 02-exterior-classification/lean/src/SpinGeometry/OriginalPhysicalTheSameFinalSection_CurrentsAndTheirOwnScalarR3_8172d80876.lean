import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd
import C30RSeatSpin.OriginalPhysicalTheSameScaledMetricAndItsOwnLogJetBoundBothOriginalCylindricalGaussCurrentsWithoutAnyReciprocalLapseR2
import TOD2_FORWARD_KN_ACTUAL_TWO_REAL_C30R_SECTIONS_WITH_THEIR_OWN_TRUE_NORMAL_MAXIMALITY_AND_CONTACT_BOUND_CONSTRUCT_ONE_FULL_UNREFLECTED_PAIRED_DIRAC_GEOMETRY_AND_ACTUAL_KILLING_DERIVATIVES_M177

/-! Apply the cylinder prices to the physical fields of the original
final section. There are no independently supplied Gauss overlap
matrices or two new currents. The remaining analytic inputs are
bounds on the pulls of the original g_H, paired two-form, curvature
and shift along that same section in a real scaled end room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery
open StationaryRicci ChartCovariance
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 1400

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

private theorem the_original_section_point_sign_has_absolute_value_at_most_one
    (D : RestActualOriginalPhysicalEndReceipt H τ) (s : SpaceModel→M)
    (y : SpaceModel) (h : s y∈H.outside) :
    |restMassActualNativeSectionPointSign H D.orientation s y|≤1 := by
  let a := s y
  let e := extChartAt STModel a
  let d := (restMassActualNativeSectionAmbientFrame H s a y).det
  have ea : a∈e.source := mem_extChartAt_source a
  have V : e.symm (e a)∈H.outside := by rw [e.left_inv ea];exact h
  have sgn : |D.orientation.sign a (e a)|=1 := by
    rcases D.orientation.sign_unit a (e a) (e.map_source ea) V with z|z <;> rw [z] <;> norm_num
  have absd : |restMassActualDetOrientation d|≤1 := by
    unfold restMassActualDetOrientation
    rw [abs_div,abs_abs]
    by_cases n : d=0
    · simp [n]
    · rw [div_self (abs_ne_zero.mpr n)] <;> exact le_rfl
  change |D.orientation.sign a (e a)*restMassActualDetOrientation d|≤1
  rw [abs_mul,sgn,one_mul]
  exact absd

private theorem a_true_section_pull_of_an_alternating_bilinear_is_alternating
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A H.outside)
    (B : MetricField M) (q : Q) (y : SpaceModel)
    (s : ∀z : M,∀u v : TVec z,B z u v= -B z v u) (i j : Ix3) :
    P.nativeForm B q y i j= -P.nativeForm B q y j i := by
  exact s _ _ _

theorem the_actual_final_section_scaled_end_bounds_its_own_physical_Gauss_current_pairings_and_its_exact_full_intrinsic_scalar
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σ : Q→H.actualOutsideOpen) (θ : ℝ)
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A H.outside)
    (E Z : RestActualSpatialDivergenceField A)
    (e : OpenPartialHomeomorph Q SpaceModel) (q : Q) (qe : q∈e.source) (φ : Q→ℝ)
    (L : Set SpaceModel) (Lo : IsOpen L) (inL : e q∈L)
    (u a : ℝ) (up : 0<u) (ap : 0<a) (aq : a≤e q 0)
    (logread : EqOn (φ ∘ e.symm) (fun y=>-Real.log (u*y 0)) L)
    (J Ginv B₀ O₀ X₀ R₀ : ℝ) (Jn : 0≤J) (Cp : 0<Ginv) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let B : MetricField M := fun x=>(pair x).2
    let Ω : MetricField M := fun x=>(pair x).1
    let b : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (D.a⁻¹ • H.T x)
    let v := P.lift ∘ e.symm
    let h := restMassActualNativeSpatialSectionPull v g
    let B' := restMassActualNativeSpatialSectionPull v B
    let Ω' := restMassActualNativeSpatialSectionPull v Ω
    let b' := fun i:Ix3=>b (v (e q)) (mfderiv NativeSpaceModel STModel v (e q) (endUnitAxis i))
    let R := actualNativeFullScalarCurvature (A.metric q) (A.chart q q)
    P.lift=(fun x=>(σ x).val) →
    (∀y,A.metric q y=knActualOriginalSectionIntrinsicMetric A (fun x=>(σ x).val) g q y) →
    (∀y i,E.vector q y i=
      restMassActualNativeSectionPointSign H D.orientation (P.lift ∘ (A.chart q).symm) y*
      restActualSpatialCyclicDensity (P.nativeForm B q y) i/actualHorizontalChartDensity (A.metric q) y) →
    Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b →
    ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart q) (A.chart q).source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    DifferentiableAt ℝ (φ ∘ (A.chart q).symm) (A.chart q q) →
    (∀y∈(A.chart q).target,(A.metric q y).transpose=A.metric q y) →
    (∀y∈(A.chart q).target,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q y) w) →
    (∀y∈e.target∩e.symm ⁻¹' (A.chart q).source,0<(h y).det) →
    (∀i j,|h (e q) i j|≤J) → (∀i j,|(h (e q))⁻¹ i j|≤Ginv) →
    (∀i j,|B' (e q) i j|≤B₀) → (∀i j,|Ω' (e q) i j|≤O₀) →
    (∀i,|b' i|≤X₀) → |actualNativeFullScalarCurvature h (e q)|≤R₀ →
    |E.pairing φ q|≤3*a⁻¹*(B₀/Real.sqrt ((6*Ginv^3)⁻¹)) ∧
    |Z.pairing φ q|≤3*a⁻¹*(27*Ginv^2*O₀*X₀) ∧
    actualHorizontalChartDensity h (e q)≤Real.sqrt (6*J^3) ∧ |R|≤R₀ := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro g pair B Ω b v h B' Ω' b' R lift metric eOld zOld cF eI dφ sy po hP hp hi bc oc xc rc
  let c := A.chart q
  let y := c q
  let s := P.lift ∘ c.symm
  let ε := restMassActualNativeSectionPointSign H D.orientation s y
  have h₀ : 0<(h (e q)).det :=
    hP _ ⟨e.map_source qe,by change e.symm (e q)∈c.source;rw [e.left_inv qe];exact A.memSource q⟩
  have ht (y : SpaceModel) : A.metric q y=P.nativeForm g q y := by
    rw [metric y]
    unfold RestActualNativeSection.nativeForm
    rw [lift]
    rfl
  have epos : s y∈H.outside := P.image (mem_univ _)
  have εa := the_original_section_point_sign_has_absolute_value_at_most_one D s y epos
  have altPhys (z : M) (v w : TVec z) : B z v w= -B z w v :=
    (kn_actual_the_genuine_retained_Faraday_and_Komar_inputs_force_full_spacetime_antisymmetry_of_both_transformed_two_forms_and_the_unintegrated_curvature_and_paired_electric_currents_before_any_cost_vanishes
      H D σ θ z v w).2.2.2.2.2
  have alt (i j : Ix3) := a_true_section_pull_of_an_alternating_bilinear_is_alternating A P B q y altPhys i j
  obtain ⟨eSmooth,rows,cov⟩ :=
    one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
      P e q q qe (A.memSource q) eI cF
  have eqH := rows g
  rw [←ht y] at eqH
  have exactE (i : Ix3) : E.vector q y i=
      ε*restActualSpatialCyclicDensity (P.nativeForm B q y) i/Real.sqrt (A.metric q y).det :=
    eOld y i
  have exactZ (i : Ix3) : Z.vector q y i=
      ((A.metric q y)⁻¹.mulVec ((P.nativeForm Ω q y).mulVec
        ((A.metric q y)⁻¹.mulVec (knActualNativeSectionOneForm P b q y)))) i := by
    rw [zOld]
    rfl
  obtain ⟨eBound,zBound,den⟩ :=
    the_two_same_original_Gauss_currents_are_uniformly_bounded_on_the_true_scaled_logarithmic_depth_by_its_physical_covariant_rows
      e q qe φ dφ (eSmooth.differentiableAt (by simp)) E Z (P.nativeForm B q y) (P.nativeForm Ω q y)
      (B' (e q)) (Ω' (e q)) (h (e q)) (knActualNativeSectionOneForm P b q y) b' ε εa alt h₀
      L Lo inL u a up ap aq logread J Ginv B₀ O₀ X₀ Jn Cp hp hi bc oc xc
      eqH (rows B) (rows Ω) (cov b) exactE exactZ
  have same :=
    the_actual_scaled_induced_metric_has_the_same_full_Gauss_scalar_as_its_original_native_chart
      P g e q q qe (A.memSource q) eI cF (fun z _=>ht z) sy po hP
  refine ⟨eBound,zBound,den,?_⟩
  change |actualNativeFullScalarCurvature (A.metric q) (A.chart q q)|≤R₀
  rw [←same]
  exact rc

#print axioms the_actual_final_section_scaled_end_bounds_its_own_physical_Gauss_current_pairings_and_its_exact_full_intrinsic_scalar
end
end EMClassification.Tod3.C30RSeatFlux
