import integration_tod3.RecoveryActualPuncturedDevelopmentGetsNativeSmoothMarking
import integration_tod3.RecoveryActualConstructedGlobalChartHasTrueNativeGeneratorAndCoframe
import TOD2_REALIZATION_MP_ACTUAL_SAME_CARTESIAN_GRADIENT_DUAL_AND_MAGNETIC_ZERO_R9

/-! Starting with a punctured homeomorphism, locally regular native
spin-development and a smooth clock shift, construct the actual
four-dimensional chart with the original *unique* normalized T. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 RestHarmonic MPCenters ConverseGlue
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_recovery_spacetime_native_and_punctured_Green_regions_are_identical
    {k:ℕ} (P:MPCenters k) (z:SpaceTimeModel) :
    restActualGraphProjection z∈(range P.mpActualEuclideanCenter)ᶜ ↔ z∈MPregion P := by
  constructor
  · intro h i he
    apply h
    refine ⟨i,?_⟩
    apply PiLp.ext
    intro j
    exact congrFun he.symm j
  · rintro h ⟨i,hi⟩
    apply h i
    exact congrArg (fun x:SpaceModel=>WithLp.ofLp x) hi.symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_H_has_whole_four_chart_from_punctured_development
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {k : ℕ} (P : MPCenters k) (b : OrbitSpace H.flow H.outside)
    (Y : OrbitSpace H.flow H.outside→SpaceModel) (F : OrbitSpace H.flow H.outside ≃ₜ EndAvoid P.mpActualEuclideanCenter)
    (read : ∀ x,(F x).val=Y x) (κ : SpaceModel→ℝ) (ks : ContDiffOn ℝ ∞ κ (range P.mpActualEuclideanCenter)ᶜ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀x:OrbitSpace H.flow H.outside,∃ w:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y ∘ w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y ∘ w.symm) (w x)).det) →
    NormalizesAtEnd H D.a⁻¹ ∧ ∃ C : ChartDiffeo H.outside (MPregion P),
      (∀ t q,C.toFun (D.product (t,q)).val=restTimeWrittenSlice (D.a*t+κ (Y q)) (Y q)) ∧
      (∀ x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
      ∀ x∈H.outside,∀ t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0 := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro native
  obtain ⟨e,es,et,ey,ef,ei⟩ := actual_recovery_punctured_homeomorphism_from_regular_development_is_native_diffeomorphism
    P.mpActualEuclideanCenter b Y F read native
  have targ (z:SpaceTimeModel) : restActualGraphProjection z∈e.target ↔ z∈MPregion P := by
    rw [et]
    exact actual_recovery_spacetime_native_and_punctured_Green_regions_are_identical P z
  obtain ⟨C,r,_,f⟩ := actual_recovery_true_global_MP_coordinates_from_one_developed_orbit_and_clock
    H τ D P D.a⁻¹ (inv_pos.mpr D.a0) e es targ κ (et.symm ▸ ks) ef ei
  refine ⟨actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres H τ D p p1 lip,
    C,?_,actual_recovery_smooth_constructed_stationary_chart_sends_true_generator H C D.a⁻¹ (inv_pos.mpr D.a0) f,f⟩
  intro t q
  simpa only [inv_inv,ey] using r t q

#print axioms actual_recovery_spacetime_native_and_punctured_Green_regions_are_identical
#print axioms actual_recovery_original_H_has_whole_four_chart_from_punctured_development
end
end EMClassification.Tod3.Recovery