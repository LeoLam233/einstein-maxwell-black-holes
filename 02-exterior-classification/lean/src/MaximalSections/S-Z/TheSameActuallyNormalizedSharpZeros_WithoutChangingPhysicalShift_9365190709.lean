import C30RTod5SharpContactContinuationR2

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- The physical continuation parameter is held at s. The native
chart solver's auxiliary shift parameter is redundant for nativeSharp s
because the actual whole sharp tensor is already assembled, not
because any physical off-diagonal entry is deleted. This exact
all-height identity is what compares residuals and pressures. -/
theorem C30RTod5ActualSameFillingSharpFamily.same_nativeSharp_full_tensor_at_every_auxiliary_parameter
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A) (s t t₀ : ℝ) :
    (F.nativeSharp s).metricAt t=(F.nativeSharp s).metricAt t₀ := by
  funext p z
  let y := (actualAxisRepack z).2
  have same (μ : ℝ) :
      (F.nativeSharp s).metricAt μ p z=(F.nativeSharp s).metricAt μ p (actualFillingNativeADMRead p y) := by
    unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (same t).trans ((F.nativeSharpReadsAllOriginalMetricSlots s t p y).trans
    ((F.nativeSharpReadsAllOriginalMetricSlots s t₀ p y).symm.trans (same t₀).symm))

/-- The original or continued finite solution at the same filled base
point, as returned by the actual open-and-closed solver, supplies
all smoothness, pressure and zero-residual inputs used in the
cofinal native comparison, without fitting a new local graph. -/
theorem C30RTod5ActualSameFillingSharpFamily.the_same_normalized_sharp_zero_pays_every_native_room_input
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (x₀ : B) (s : ℝ) (u : B→ᵇℝ)
    (C : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (Z : C30RTod5ActualNormalizedSharpZero F x₀ s u) :
    u x₀=0 ∧
    (∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target) ∧
    ∀ t,(F.nativeSharp s).pressureAdmissible t u ∧
      actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) t u=0 := by
  obtain ⟨S,U,P,E⟩ := Z
  refine ⟨U,fun p=>contMDiffOn_iff_contDiffOn.mp (S.comp_contMDiffOn (C p)),fun t=>?_⟩
  have K := F.same_nativeSharp_full_tensor_at_every_auxiliary_parameter s t 0
  constructor
  · unfold ActualFillingNativeADMAtlas.pressureAdmissible at *
    rwa [K]
  · unfold actualFillingCompactADMPhysicalResidual at *
    rwa [K]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5ActualSameFillingSharpFamily.same_nativeSharp_full_tensor_at_every_auxiliary_parameter
#print axioms EMClassification.Tod4.C30RTod5ActualSameFillingSharpFamily.the_same_normalized_sharp_zero_pays_every_native_room_input
