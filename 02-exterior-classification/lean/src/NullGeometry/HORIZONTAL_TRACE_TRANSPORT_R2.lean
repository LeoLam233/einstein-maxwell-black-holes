import NULL_AREA_BASE_SPLIT_HORIZONTAL_R5
import TOD6_AFFINE_SLOPE_TRACE_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The Fubini line derivative represents the actual horizontal
slope almost everywhere in the measure-preserving split. -/
theorem nullArea_baseSplit_slopes_ae (i : Fin 3) {b : SpaceModel → ℝ} {K : NNReal}
    (hb : LipschitzWith K b) :
    ∀ᵐ p : LabelPlane × ℝ,
      deriv (fun r => b ((nullAreaBaseSplit i).symm (p.1,r))) p.2 =
        fderiv ℝ b ((nullAreaBaseSplit i).symm p) (nullAreaWrittenAxis i) := by
  have he := (nullAreaBaseSplit_preserving i).symm
  filter_upwards [he.quasiMeasurePreserving.ae hb.ae_differentiableAt] with p hp
  exact (nullAreaBaseSplit_height_hasDerivAt i p.1 p.2 hp).deriv

theorem nullArea_horizontalSplit_trace_read (i : Fin 3) {b : SpaceModel → ℝ} {K : NNReal}
    (hb : LipschitzWith K b) {W : SpaceTimeModel → ℝ}
    (hW : Continuous W) (hK : HasCompactSupport W) :
    let J := fluxBoxFrame 1 (by norm_num)
    let E := (nullAreaBaseSplit i).symm
    let ψ := fun p : LabelPlane × ℝ =>
      deriv (fun r => b (E (p.1,r))) p.2 * W (J (b (E p),E p))
    let θ := fun y => fderiv ℝ b y (nullAreaWrittenAxis i) * W (J (b y,y))
    Integrable ψ ∧ (∫ p, ψ p) = ∫ x, θ x := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let E := (nullAreaBaseSplit i).symm
  let ψ := fun p : LabelPlane × ℝ =>
      deriv (fun r => b (E (p.1,r))) p.2 * W (J (b (E p),E p))
  let θ := fun y => fderiv ℝ b y (nullAreaWrittenAxis i) * W (J (b y,y))
  have hr : ψ =ᵐ[volume] θ ∘ E := by
    filter_upwards [nullArea_baseSplit_slopes_ae i hb] with p hp
    exact congrArg (fun v : ℝ => v* W (J (b (E p),E p))) hp
  have hE := (nullAreaBaseSplit_preserving i).symm
  have hθ : Integrable θ := nullArea_affine_slopeTrace_integrable hb i hW hK
  exact ⟨(hE.integrable_comp_of_integrable hθ).congr hr.symm,
    (integral_congr_ae hr).trans (hE.integral_comp' θ)⟩

end
end EMClassification
#print axioms EMClassification.nullArea_baseSplit_slopes_ae
#print axioms EMClassification.nullArea_horizontalSplit_trace_read
