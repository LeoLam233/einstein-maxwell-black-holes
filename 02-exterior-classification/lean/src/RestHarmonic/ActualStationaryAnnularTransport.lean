import integration_tod3.RestActualStationaryNativeSystem
import integration_tod3.RestActualSamePhysicalAnnularInterior

/-! The fixed annular estimate is transported by the actual
affine map to the original harmonic chart, keeping the same
full metric, two potentials and quadratic sources. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restUncenteredAnnularScalar (f : SpaceModel→ℝ) (z : SpaceModel) (R : ℝ) : SpaceModel→ℝ :=
  f ∘ restScaledAnnularMap z R

theorem rest_actual_uncentered_annular_direction
    (f : SpaceModel→ℝ) (z x e : SpaceModel) (R : ℝ)
    (hf : DifferentiableAt ℝ f (restScaledAnnularMap z R x)) :
    graphDir e (restUncenteredAnnularScalar f z R) x=
      R*graphDir e f (restScaledAnnularMap z R x) := by
  have H := hf.hasFDerivAt.comp x (rest_actual_scaled_annular_map_hasFDerivAt z x R)
  unfold graphDir restUncenteredAnnularScalar
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  simp only [smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem rest_actual_uncentered_annular_Hessian
    (f : SpaceModel→ℝ) (z x : SpaceModel) (R : ℝ)
    (hf : ContDiffAt ℝ 2 f (restScaledAnnularMap z R x))
    (hN : ∀ᶠ y in 𝓝 (restScaledAnnularMap z R x),DifferentiableAt ℝ f y)
    (a b : Ix3) :
    graphCoreHessian (restUncenteredAnnularScalar f z R) x a b=
      R^2*graphCoreHessian f (restScaledAnnularMap z R x) a b := by
  let φ := restScaledAnnularMap z R
  let F := graphDir (endUnitAxis b) f
  have P : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f (φ y) :=
    (rest_actual_scaled_annular_map_contDiff z R).continuous.continuousAt hN
  have E : graphDir (endUnitAxis b) (restUncenteredAnnularScalar f z R)=ᶠ[𝓝 x]
      (fun y=>R*F (φ y)) := P.mono (fun y h=>rest_actual_uncentered_annular_direction f z y _ R h)
  have D : DifferentiableAt ℝ F (φ x) :=
    (((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const) :
      ContDiffAt ℝ 1 F (φ x)).differentiableAt (by norm_num)
  have d := (D.hasFDerivAt.comp x (rest_actual_scaled_annular_map_hasFDerivAt z x R)).const_mul R
  change HasFDerivAt (fun y=>R*F (φ y)) _ x at d
  unfold graphCoreHessian
  change fderiv ℝ (graphDir (endUnitAxis b) (restUncenteredAnnularScalar f z R)) x (endUnitAxis a)=_
  rw [E.fderiv_eq,d.fderiv,smul_apply,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,smul_eq_mul]
  change R*(R*graphDir (endUnitAxis a) F (φ x))=R^2*graphDir (endUnitAxis a) F (φ x)
  ring

theorem rest_original_stationary_metric_is_same_state
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ) (x : SpaceModel) :
    restActualAnnularStateMetric (C.state τ) x=C.metric (restTimeWrittenSlice τ x) := by
  ext a b
  change originalRestFlatMetric a b+
    (C.metric (restTimeWrittenSlice τ x) a b-originalRestFlatMetric a b)=_
  ring

theorem rest_original_stationary_state_smooth
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ) (k : RestPhysicalComponent)
    (U : Set SpaceModel) (hM : MapsTo (restTimeWrittenSlice τ) U V) :
    ContDiffOn ℝ ∞ (C.state τ k) U := by
  have H : ContDiff ℝ ∞ (restTimeWrittenSlice τ) :=
    contDiff_const.add restSpatialToSpaceTime.contDiff
  cases k with
  | inl ab => exact ((C.metricSmooth ab.1 ab.2).comp H.contDiffOn hM).sub contDiffOn_const
  | inr m => exact (rest_actual_stationary_potential_smooth C m).comp H.contDiffOn hM

theorem rest_actual_affine_native_principal_and_source
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (z x : SpaceModel) (R : ℝ)
    (hx : restTimeWrittenSlice τ (restScaledAnnularMap z R x)∈V) (i : RestPhysicalComponent) :
    let u := fun j=>restUncenteredAnnularScalar (C.state τ j) z R
    actualNewtonMatrixContraction (fun y a b=>restActualAnnularStatePrincipal u y a b)
      (graphCoreHessian (u i)) x=restActualAnnularStateSource u C.orientation i x := by
  let φ := restScaledAnnularMap z R
  let W := C.state τ
  let u := fun j=>restUncenteredAnnularScalar (W j) z R
  let U := (restTimeWrittenSlice τ) ⁻¹' V
  have UO : IsOpen U := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have hc (j : RestPhysicalComponent) := rest_original_stationary_state_smooth C τ j U (fun _ h=>h)
  have D (j : RestPhysicalComponent) (y : SpaceModel) (hy : y∈U) :
      ContDiffAt ℝ ∞ (W j) y := (hc j y hy).contDiffAt (UO.mem_nhds hy)
  have hxU : φ x∈U := hx
  have G : restActualAnnularStateMetric u x=C.metric (restTimeWrittenSlice τ (φ x)) :=
    rest_original_stationary_metric_is_same_state C τ (φ x)
  have H (a b : Ix3) : graphCoreHessian (u i) x a b=R^2*graphCoreHessian (W i) (φ x) a b :=
    rest_actual_uncentered_annular_Hessian (W i) z x R ((D i (φ x) hxU).of_le (by simp))
      ((UO.eventually_mem hxU).mono (fun y hy=>(D i y hy).differentiableAt (by simp))) a b
  have j (a : RestSpatialJetIndex) :
      graphDir (endUnitAxis a.1) (u a.2) x=R*graphDir (endUnitAxis a.1) (W a.2) (φ x) :=
    rest_actual_uncentered_annular_direction (W a.2) z x _ R ((D a.2 (φ x) hxU).differentiableAt (by simp))
  have Q := rest_actual_stationary_chart_same_quadratic_system C τ (φ x) hx i
  have S : restActualAnnularStateSource u C.orientation i x=R^2*C.actualQuadratic τ i (φ x) := by
    unfold restActualAnnularStateSource RestActualStationaryChart.actualQuadratic
    rw [G]
    simp_rw [j]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>?_ ))
    change restPhysicalNativeCoefficient C.orientation i a b (C.metric (restTimeWrittenSlice τ (φ x)))*
      (R*graphDir (endUnitAxis a.1) (W a.2) (φ x))*(R*graphDir (endUnitAxis b.1) (W b.2) (φ x))=
      R^2*(restPhysicalNativeCoefficient C.orientation i a b (C.metric (restTimeWrittenSlice τ (φ x)))*
      graphDir (endUnitAxis a.1) (W a.2) (φ x)*graphDir (endUnitAxis b.1) (W b.2) (φ x))
    ring
  have Q' : (∑ a : Ix3,∑ b : Ix3,
      restSpatialBlock ((C.metric (restTimeWrittenSlice τ (φ x)))⁻¹) a b*
        graphCoreHessian (W i) (φ x) a b)=C.actualQuadratic τ i (φ x) := Q
  change (∑ a : Ix3,∑ b : Ix3,
    restSpatialBlock ((restActualAnnularStateMetric u x)⁻¹) a b*
      graphCoreHessian (u i) x a b)=restActualAnnularStateSource u C.orientation i x
  rw [S,←Q',G]
  simp_rw [H]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))

#print axioms rest_actual_uncentered_annular_Hessian
#print axioms rest_original_stationary_metric_is_same_state
#print axioms rest_actual_affine_native_principal_and_source
end
end EMClassification.Tod3.RestHarmonic