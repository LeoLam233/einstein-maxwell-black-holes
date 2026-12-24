import TOD4_SCHAUDER_NEWTON_ACTUAL_RAY_POLE_R6
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The actual Haar polar receipt for the Euclidean Newton point
source. The calculation retains the same test on every unit ray and
the dimension-three density r². -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

abbrev GraphUnitSphere := sphere (0 : SpaceModel) 1
abbrev GraphPositiveRay := Ioi (0 : ℝ)

theorem actualGraphPolar_integral_three
    (f : SpaceModel→ℝ) (hf : Integrable f volume) :
    (∫ x,f x)=∫ vdir : GraphUnitSphere,
      (∫ r in Ioi (0:ℝ),r^2*f (r • vdir.val)) ∂(volume : Measure SpaceModel).toSphere := by
  let μ : Measure SpaceModel := volume
  let H := homeomorphUnitSphereProd SpaceModel
  let F : GraphUnitSphere×GraphPositiveRay→ℝ := fun z=>f (z.2.val • z.1.val)
  let ext := ({0}ᶜ : Set SpaceModel)
  have hMeas : MeasurableSet ext := (measurableSet_singleton _).compl
  have hD : Module.finrank ℝ SpaceModel = 3 := finrank_euclideanSpace_fin
  have he : F ∘ H = f ∘ (Subtype.val : ext→SpaceModel) := by
    funext x
    have h : (H.symm (H x)).val=(H x).2.val • (H x).1.val := rfl
    rw [H.symm_apply_apply] at h
    exact congrArg f h.symm
  have hMP : MeasurePreserving H (μ.comap (Subtype.val : ext→SpaceModel))
      (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hD] at h
    exact h
  have hfc : Integrable (f ∘ (Subtype.val : ext → SpaceModel)) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hMeas).1 hf.integrableOn
  have hI : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    apply (hMP.integrable_comp_emb (g:=F) (Homeomorph.measurableEmbedding _)).1
    rwa [he]
  have h₁ : (∫ x,f x ∂μ) = ∫ x : ext,(F ∘ H) x ∂μ.comap Subtype.val := by
    rw [he]
    change (∫ x,f x ∂μ)=∫ x : ext,f x.val ∂μ.comap Subtype.val
    rw [integral_subtype_comap hMeas f]
    exact (restrict_compl_singleton (μ:=μ) 0).symm ▸ rfl
  have h₂ : (∫ x : ext,(F ∘ H) x ∂μ.comap Subtype.val)=
      ∫ p,F p ∂μ.toSphere.prod (Measure.volumeIoiPow 2) :=
    hMP.integral_comp (Homeomorph.measurableEmbedding _) F
  have hRay (vdir : GraphUnitSphere) :
      (∫ r : GraphPositiveRay,f (r.val • vdir.val) ∂Measure.volumeIoiPow 2) =
        ∫ r in Ioi (0:ℝ),r^2*f (r • vdir.val) := by
    have hPow : Measurable (fun r : GraphPositiveRay => Real.toNNReal (r.val^2)) :=
      (measurable_subtype_coe.pow_const _).real_toNNReal
    unfold Measure.volumeIoiPow
    change (∫ r : GraphPositiveRay,f (r.val • vdir.val) ∂(Measure.comap Subtype.val volume).withDensity
      (fun r=>((Real.toNNReal (r.val^2) : NNReal) : ENNReal))) = _
    rw [integral_withDensity_eq_integral_smul hPow]
    rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ=>Real.toNNReal (r^2) • f (r • vdir.val))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change Real.toNNReal (r^2) • f (r • vdir.val)=r^2*f (r • vdir.val)
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r),smul_eq_mul]
  calc
    _ = ∫ x : ext,(F ∘ H) x ∂μ.comap Subtype.val := h₁
    _ = ∫ p,F p ∂μ.toSphere.prod (Measure.volumeIoiPow 2) := h₂
    _ = ∫ vdir : GraphUnitSphere,(∫ r : GraphPositiveRay,f (r.val • vdir.val) ∂Measure.volumeIoiPow 2)
      ∂μ.toSphere := integral_prod _ hI
    _ = _ := integral_congr_ae (Eventually.of_forall hRay)

theorem actualNewton_weak_unit_pole_of_integrable
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ)
    (hI : Integrable (graphNewtonGradientPair φ) volume) :
    -(∫ x,graphNewtonGradientPair φ x)=φ 0 := by
  rw [actualGraphPolar_integral_three _ hI]
  have hRead (vdir : GraphUnitSphere) :
      (∫ r in Ioi (0:ℝ),r^2*graphNewtonGradientPair φ (r • vdir.val))=
        -graphNewtonScale*φ 0 := by
    have hdir : ‖vdir.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using vdir.property
    calc
      _ = ∫ r in Ioi (0:ℝ),graphNewtonScale*fderiv ℝ φ (r • vdir.val) vdir.val := by
        apply setIntegral_congr_fun measurableSet_Ioi
        exact fun r hr=>actualNewton_radial_pair_exact φ vdir.val hdir r hr
      _ = _ := by rw [integral_const_mul,actualNewton_unit_ray_test_receipt φ hφ hC vdir.val hdir]; ring
  simp_rw [hRead]
  rw [integral_const,actualNewton_sphere_area,smul_eq_mul]
  unfold graphNewtonScale
  field_simp [Real.pi_ne_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphPolar_integral_three
#print axioms EMClassification.Tod4.actualNewton_weak_unit_pole_of_integrable