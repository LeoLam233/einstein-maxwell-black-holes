import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_INVERSE_ATLAS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_AFFINE_TUBE_TAIL_ASSEMBLY
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
   [CompleteSpace B] [FiniteDimensional ℝ B]

/-- Restrict the actual local inverse atlas to the positive strip.
The lifted path lives in the honest open subtype, so the inverse
will not inadvertently return a negative radial coordinate. -/
theorem horizon_positive_tube_atlas_from_original_written_jets
    (Ψ : ℝ × (B × ℝ) → M) (rb rr : ℝ)
    (hdim : Module.finrank ℝ (ℝ × (B × ℝ)) = Module.finrank ℝ SpaceTimeModel)
    (hAt : ∀ q ∈ horizonGeneratorPositiveTube B rb rr,
      ∃ p : M, (∀ᶠ y in 𝓝 q, Ψ y ∈ (extChartAt STModel p).source) ∧
        ContDiffAt ℝ (1+1) (extChartAt STModel p ∘ Ψ) q ∧
        Injective (fderiv ℝ (extChartAt STModel p ∘ Ψ) q)) :
    let Y := horizonGeneratorPositiveTube B rb rr
    let F : Y → M := fun z => Ψ z.val
    ∀ q : Y, ∃ e : OpenPartialHomeomorph Y M, q ∈ e.source ∧ EqOn e F e.source := by
  dsimp only
  intro q
  let U := horizonGeneratorPositiveTube B rb rr
  have hU : IsOpen U := by
    have hb : Continuous (fun q : ℝ × (B × ℝ) => ‖q.2.1‖) :=
      (continuous_fst.comp continuous_snd : Continuous (fun q : ℝ × (B × ℝ) => q.2.1)).norm
    have h₁ := isOpen_lt hb (show Continuous (fun _ : ℝ × (B × ℝ) => rb) from continuous_const)
    have h₂ := (isOpen_Ioo : IsOpen (Ioo (0:ℝ) rr)).preimage (continuous_snd.comp continuous_snd :
      Continuous (fun q : ℝ × (B × ℝ) => q.2.2))
    exact h₁.inter h₂
  obtain ⟨p,hSrc,hD,hI⟩ := hAt q.val q.property
  obtain ⟨a,hqa,ha⟩ := horizon_generator_actual_tube_local_inverse_from_written
    Ψ q.val p hdim hSrc hD hI
  let _ : Nonempty U := ⟨q⟩
  let v : U → ℝ × (B × ℝ) := Subtype.val
  have hv : Topology.IsOpenEmbedding v := hU.isOpenEmbedding_subtypeVal
  let j := hv.toOpenPartialHomeomorph v
  have hj : (j : U → ℝ × (B × ℝ)) = v := hv.toOpenPartialHomeomorph_apply v
  refine ⟨j.trans a,?_,?_⟩
  · change q ∈ j.source ∧ j q ∈ a.source
    exact ⟨by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ _,
      by rw [show j q = v q from congrFun hj q]; exact hqa⟩
  · intro z hz
    have hs : j z ∈ a.source := hz.2
    change a (j z) = Ψ (v z)
    rw [ha hs,show j z = v z from congrFun hj z]

end
end EMClassification
#print axioms EMClassification.horizon_positive_tube_atlas_from_original_written_jets