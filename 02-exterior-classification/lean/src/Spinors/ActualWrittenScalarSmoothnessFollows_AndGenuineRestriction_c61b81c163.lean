import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualRestrictedPhysicalLift
import integration_tod3.RestActualLapseStrictGlobal

/-! A scalar function only, such as the squared spin norm or the positive
regularized amplitude, may be evaluated after the true metric reflection.
Its genuine written smoothness and restriction to an original open half
use the same chart germs. No smooth matter data are extended by this step. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualNativeSpatialIsometry.actual_same_scalar_written_smoothness_after_the_genuine_isometry
    {ρ : M≃ₜ M} (H : ActualNativeSpatialIsometry A ρ)
    (f : M→ℝ) (fs : restActualSpatialWrittenSmooth A f) :
    restActualSpatialWrittenSmooth A (f ∘ ρ) := by
  intro p y hy
  let e := A.chart p
  let x := e.symm y
  let q := ρ x
  let e' := A.chart q
  let T := e' ∘ ρ ∘ e.symm
  have s : ρ (e.symm y)∈e'.source := A.memSource q
  have tgt : T y∈e'.target := e'.map_source s
  have yt : y∈A.isometryWrittenOverlap ρ p q := ⟨hy,s⟩
  have Tc : ContDiffAt ℝ ∞ T y := ((H.chartSmooth p q) y yt).contDiffAt
    ((A.isometryWrittenOverlap_open ρ p q).mem_nhds yt)
  have U : ContDiffAt ℝ ∞ (f ∘ e'.symm) (T y) :=
    ((fs q (T y) tgt).contDiffAt (e'.open_target.mem_nhds tgt))
  have g : (f ∘ ρ) ∘ e.symm=ᶠ[𝓝 y](f ∘ e'.symm) ∘ T := by
    filter_upwards [(A.isometryWrittenOverlap_open ρ p q).eventually_mem yt] with z hz
    change f (ρ (e.symm z))=f (e'.symm (e' (ρ (e.symm z))))
    have hz' : ρ (e.symm z)∈e'.source := hz.2
    exact congrArg f (e'.left_inv hz').symm
  exact ((U.comp y Tc).congr_of_eventuallyEq g).contDiffWithinAt

theorem ActualSpatialMetricAtlas.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (f : M→ℝ)
    (fs : restActualSpatialWrittenSmooth A f) :
    restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (f ∘ Subtype.val) := by
  intro p
  have incl : (A.restrictOpenChart U Uo p).target⊆(A.chart p.val).target := by
    rw [A.restrictOpenChart_target U Uo p]
    exact inter_subset_left
  exact ((fs p.val).mono incl).congr (fun y hy=>congrArg f (A.restrictOpenChart_inv_apply U Uo p y hy))

#print axioms ActualNativeSpatialIsometry.actual_same_scalar_written_smoothness_after_the_genuine_isometry
#print axioms ActualSpatialMetricAtlas.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas
end
end EMClassification.Tod3.SpinClifford
