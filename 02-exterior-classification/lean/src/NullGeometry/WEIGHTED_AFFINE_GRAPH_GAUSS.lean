import TOD6_AFFINE_HORIZONTAL_FLUX_R4
import TOD6_AFFINE_VERTICAL_FLUX_R3
import TOD6_WEIGHTED_GRAPH_ASSEMBLE

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Weighted affine chart Gauss identity with the complete signed
Lipschitz graph trace. Each of the four weighted components is
localized first; graph derivatives are those from the actual
horizontal measure-preserving coordinates. -/
theorem nullArea_weightedAffine_graphGauss {b : SpaceModel → ℝ} {K : NNReal}
    (hb : LipschitzWith K b) {b₀ b₁ : ℝ} (hRange : ∀ x, b x ∈ Icc b₀ b₁)
    (W : Ix4 → SpaceTimeModel → ℝ)
    (hW : ∀ i, ContDiff ℝ 1 (W i)) (hK : ∀ i, HasCompactSupport (W i)) :
    let J := fluxBoxFrame 1 (by norm_num)
    let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
    let V := fun y : SpaceModel =>
      (W 0 (J (b y,y)), WithLp.toLp 2 (fun j : Fin 3 => W j.succ (J (b y,y))))
    (∫ z in A, (∑ i : Ix4, fderiv ℝ (W i) z (eAxis i))) =
      ∫ y, nullAreaGraphFluxDensity b 1 V y := by
  let J := fluxBoxFrame 1 (by norm_num)
  let T := fun y : SpaceModel => J (b y,y)
  let A : Set SpaceTimeModel := {z | z 0 < b (nullAreaGraphProjection z)}
  let V := fun y : SpaceModel => (W 0 (T y), WithLp.toLp 2 (fun j : Fin 3 => W j.succ (T y)))
  have hI (i : Ix4) : IntegrableOn (fun z => fderiv ℝ (W i) z (eAxis i)) A :=
    (nullArea_partial_integrable volume (hW i) (hK i) (eAxis i)).integrableOn
  have hT : Continuous T := J.continuous.comp (hb.continuous.prodMk continuous_id)
  let D := nullAreaGraphProjection '' tsupport (W 0)
  have hCompact : IsCompact D := (hK 0).image nullAreaGraphProjection.continuous
  have hSupp : support (W 0 ∘ T) ⊆ D := by
    intro y hy
    exact ⟨T y,subset_closure hy,(nullArea_fluxBoxFrame_one_coords (b y) y).2⟩
  have hK0 : HasCompactSupport (W 0 ∘ T) :=
    hCompact.of_isClosed_subset isClosed_closure (closure_minimal hSupp hCompact.isClosed)
  have hu : Integrable (fun y => (V y).1) :=
    ((hW 0).continuous.comp hT).integrable_of_hasCompactSupport hK0
  have hH (j : Fin 3) :
      Integrable (fun y => fderiv ℝ b y (nullAreaWrittenAxis j) * (V y).2 j) :=
    nullArea_affine_slopeTrace_integrable hb j (hW j.succ).continuous (hK j.succ)
  have hV := nullArea_affine_vertical_flux b hb.continuous b₀ (fun x => (hRange x).1)
    (hW 0) (hK 0)
  have hHoriz (j : Fin 3) :=
    nullArea_affine_horizontal_flux hb hRange j (hW j.succ) (hK j.succ)
  refine nullArea_weightedGraph_flux_assemble 1 b V volume volume W hI ?_ ?_ ?_ ?_
  · simpa only [Pi.one_apply,one_mul] using hu
  · intro j
    simpa only [Pi.one_apply,one_mul] using hH j
  · simpa only [Pi.one_apply,one_mul] using hV
  · intro j
    simpa only [Pi.one_apply,one_mul] using hHoriz j

end
end EMClassification
#print axioms EMClassification.nullArea_weightedAffine_graphGauss
