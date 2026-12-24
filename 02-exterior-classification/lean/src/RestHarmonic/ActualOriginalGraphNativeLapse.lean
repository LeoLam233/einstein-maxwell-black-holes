import integration_tod3.RestActualHarmonicAdaptedTube
import TOD4_ACTUAL_ORIENTATION_JACOBIAN_R3

/-! The cofinal lapse of the actual maximal graph is the normal
contraction with the very same normalized original Killing field.
Both the physical height and the four-dimensional chart may vary;
no independent asymptotic normal or metric is introduced. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_harmonic_graph_lapse_is_same_physical_normal_contraction
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R : ℝ) (RD : D.cutRadius≤R) (B : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (u : OrbitSpace H.flow H.outside→ℝ) (x : SpaceModel) (hx : x∈e.target) (hR : R<‖x‖) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel RModel ∞ u →
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
    let s := restMassActualOriginalGraphSection H τ D u ∘ e.symm
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    let G := restActualOriginalAdaptedMetric C v
    let p := s x
    ∀ n : TangentSpace STModel p,
      H.g p n n= -1 →
      (∀ i : Ix3,H.g p n (mfderiv NativeSpaceModel STModel s x (endUnitAxis i))=0) →
      H.g p n (H.T p)<0 →
      0<(restMassActualNativeSpatialSectionPull s H.g x).det →
      restMassTrueGraphLapse G (restTimeWrittenSlice τ x)= -D.a⁻¹*H.g p n (H.T p) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro eC uC
  let A := restMassActualSameOriginalWholeStationaryShear H τ D R RD
  let C := A.toPhysicalChart
  let s := restMassActualOriginalGraphSection H τ D u ∘ e.symm
  let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
  let G := restActualOriginalAdaptedMetric C v
  let φ := restActualGraphTimeShear v
  let P := fun y=>restTimeWrittenSlice (τ+v y) y
  let z := restTimeWrittenSlice τ x
  let p := s x
  let a := extChartAt STModel p
  let f := restMassActualOriginalHarmonicTailWrittenMap H D.a D.a0 D.m A.inverseChart p
  let F := f ∘ φ
  let B₀ := coordTensor H.g p
  change ∀ n : TangentSpace STModel p, H.g p n n= -1 →
    (∀ i : Ix3,H.g p n (mfderiv NativeSpaceModel STModel s x (endUnitAxis i))=0) →
    H.g p n (H.T p)<0 → 0<(restMassActualNativeSpatialSectionPull s H.g x).det →
    restMassTrueGraphLapse G z= -D.a⁻¹*H.g p n (H.T p)
  intro n nu ns nt hp
  have zφ : φ z=P x := rest_actual_graph_time_shear_really_translates v τ x
  have E (y : SpaceModel) (hy : y∈e.target) : s y=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart (P y) :=
    rest_mass_actual_original_product_graph_same_harmonic_height_exact H τ D e cut u y hy
  have src : p∈a.source := mem_extChartAt_source p
  have Pphys : restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart (P x)=p := (E x hx).symm
  have HP : restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m A.inverseChart (P x)∈a.source :=
    Pphys.symm ▸ src
  have zV : z∈normActualRestPhysicalFarCoordinates R := by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact hR
  have Pz : P x∈normActualRestPhysicalFarCoordinates R := zφ ▸
    rest_mass_actual_harmonic_graph_shear_maps_whole_same_tube v R zV
  have Rz : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame
      D.a D.a0 D.m).symm (A.inverseChart (P x)))).2‖ := by
    have hr := (D.simultaneousCut x (B.trans_lt hR)).2.1
    have T := rest_mass_actual_harmonic_physical_time_shift_preserves_exact_raw_spatial_label H τ D
      (restTimeWrittenSlice τ x) (v x)
    rw [rest_mass_actual_written_time_translate_axis_exact] at T
    change H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame
      D.a D.a0 D.m).symm (D.A.inverseChart (restTimeWrittenSlice (τ+v x) x)))).2‖
    rw [T]
    exact hr
  have X := rest_mass_actual_original_harmonic_tail_native_lens_fields H D.a D.a0 D.m
    A p (P x) Pz Rz HP
  have GC : C.metric (P x)=actualCoordinatePull f B₀ (P x) := by
    rw [A.physical_chart_is_literal.1,D.preMetric]
    exact X.2.2.2 H.g H.metric_stationary
  have vC : ContDiffOn ℝ ∞ v e.target :=
    rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D e u eC uC
  have pr : restActualGraphProjection z=x := rest_actual_graph_projection_slice τ x
  have vD := ((vC x hx).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hvD : DifferentiableAt ℝ v (restActualGraphProjection z) := pr.symm ▸ vD
  have phD : DifferentiableAt ℝ φ z := by
    unfold φ restActualGraphTimeShear
    exact differentiableAt_id.add ((hvD.comp z restActualGraphProjection.differentiableAt).smul
      (differentiableAt_const (eAxis 0)))
  have fD : DifferentiableAt ℝ f (P x) := X.1.differentiableAt (by simp)
  have J := (zφ.symm ▸ fD : DifferentiableAt ℝ f (φ z)).hasFDerivAt.comp z phD.hasFDerivAt
  have FD : DifferentiableAt ℝ F z := J.differentiableAt
  have FG : G z=actualCoordinatePull F B₀ z := by
    rw [show actualCoordinatePull F B₀ z=actualCoordinatePull φ (actualCoordinatePull f B₀) z from
      rest_mass_actual_coord_two_pull_comp f φ B₀ z (zφ.symm ▸ fD) phD]
    change (actualChartJacobian φ z).transpose*C.metric (φ z)*actualChartJacobian φ z=
      (actualChartJacobian φ z).transpose*actualCoordinatePull f B₀ (φ z)*actualChartJacobian φ z
    rw [zφ,GC]
  have atP : F z=a p := by
    change f (φ z)=a p
    rw [zφ]
    exact congrArg a Pphys
  let T' := mfderiv STModel NativeSpaceTimeModel a p (H.T p)
  let n' := mfderiv STModel NativeSpaceTimeModel a p n
  have TX : writtenGenerator H.flow p (f (P x))=T' := by
    have Q := writtenGenerator_eq_actual H p (f (P x)) X.2.1
    have fp : f (P x)=a p := congrArg a Pphys
    change writtenGenerator H.flow p (f (P x))=
      mfderiv STModel NativeSpaceTimeModel a (a.symm (f (P x))) (H.T (a.symm (f (P x)))) at Q
    rw [fp,a.left_inv src] at Q
    rwa [fp]
  have time : fderiv ℝ F z (eAxis 0)=D.a⁻¹ • T' := by
    rw [J.fderiv,ContinuousLinearMap.comp_apply,
      rest_mass_actual_adapted_graph_time_axis_is_unshifted_before_chart v z hvD,zφ]
    exact X.2.2.1.trans (congrArg (fun y : SpaceTimeModel=>D.a⁻¹ • y) TX)
  have PA : ∀ w₁ w₂ : TangentSpace STModel p,chartB B₀ (F z)
      (mfderiv STModel NativeSpaceTimeModel a p w₁) (mfderiv STModel NativeSpaceTimeModel a p w₂)=
        H.g p w₁ w₂ := by
    intro w₁ w₂
    rw [atP]
    let L : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel a p
    let K : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel a.symm (a p)
    have P₁ : K (L w₁)=w₁ := physicalTangent_chart_right_inverse_at_source p p src w₁
    have P₂ : K (L w₂)=w₂ := physicalTangent_chart_right_inverse_at_source p p src w₂
    change chartB (coordTensor H.g p) (a p) (L w₁) (L w₂)=H.g p w₁ w₂
    calc
      _=H.g (a.symm (a p)) (K (L w₁)) (K (L w₂)) :=
        chartB_physical H.g p (a p) (L w₁) (L w₂)
      _=_ := by rw [P₁,P₂,a.left_inv src]
  have Ss := rest_mass_actual_global_graph_section_is_smooth H τ D u uC
  have sC : ContMDiffOn NativeSpaceModel STModel ∞ s e.target :=
    (Ss.contMDiffOn (s:=Set.univ)).comp eC (fun _ _=>mem_univ _)
  have sd := (sC.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have ad := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show p∈(chartAt SpaceTimeModel p).source by simpa only [a,extChartAt_source] using src)
  have GERM : (a ∘ s)=ᶠ[𝓝 x](F ∘ restTimeWrittenSlice τ) := by
    filter_upwards [e.open_target.eventually_mem hx] with y hy
    change a (s y)=f (φ (restTimeWrittenSlice τ y))
    have T : φ (restTimeWrittenSlice τ y)=P y := rest_actual_graph_time_shear_really_translates v τ y
    rw [T]
    exact congrArg a (E y hy)
  have Jthin := FD.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt τ x)
  have sp (i : Ix3) : fderiv ℝ F z (eAxis i.succ)=
      mfderiv STModel NativeSpaceTimeModel a p (mfderiv NativeSpaceModel STModel s x (endUnitAxis i)) := by
    have H₁ := congrArg (fun L : SpaceModel→L[ℝ]SpaceTimeModel=>L (endUnitAxis i)) Jthin.fderiv
    change fderiv ℝ (F ∘ restTimeWrittenSlice τ) x (endUnitAxis i)=
      fderiv ℝ F z (restSpatialToSpaceTime (endUnitAxis i)) at H₁
    rw [rest_spatial_to_true_axes i,←GERM.fderiv_eq] at H₁
    rw [←H₁,←mfderiv_eq_fderiv,mfderiv_comp x ad sd]
    rfl
  have KL := rest_mass_actual_graph_stationary_tube_has_true_connection C v e.target
    e.open_target vC z zV (pr.symm ▸ hx)
  have hM := rest_mass_actual_original_graph_native_metric_reads_same_harmonic_adaptation H τ D R RD B
    e cut u x hx hR eC uC
  have Spos : 0<(restMassPhysicalSpatialBlock G z).det := by
    rw [←hM]
    exact hp
  have O := rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity B₀ G F z FD FG KL.2.ne
  have U : chartB B₀ (F z) n' n'= -1 := (PA n n).trans nu
  have SP (i : Ix3) : chartB B₀ (F z) n' (fderiv ℝ F z (eAxis i.succ))=0 := by
    rw [sp i]
    exact (PA n _).trans (ns i)
  have N : chartB B₀ (F z) n' T'<0 := (PA n (H.T p)).symm ▸ nt
  have K := rest_mass_actual_adapted_lapse_reads_original_physical_normal F B₀ z FD n' T' D.a⁻¹
    (inv_pos.mpr D.a0) U SP N time G FG KL.1 KL.2 Spos O
  rwa [PA n (H.T p)] at K

#print axioms rest_mass_actual_harmonic_graph_lapse_is_same_physical_normal_contraction
end
end EMClassification.Tod3.RestHarmonic
