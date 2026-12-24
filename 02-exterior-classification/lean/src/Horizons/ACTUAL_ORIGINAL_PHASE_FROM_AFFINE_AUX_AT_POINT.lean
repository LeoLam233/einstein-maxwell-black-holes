import TOD6_HORIZON_ACTUAL_AFFINE_INVERSE_GIVES_AUX_NULL_JET_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The true auxiliary-clock affine arc defines one physical phase.
Its normalized equation is verified in every original chart, rather
than treating written velocity coordinates as absolute labels. -/
theorem ClassificationInput.actual_original_phase_from_affine_aux_inverse_at_point
    (H : ClassificationInput (M:=M) (S:=S)) (O : (p : M) → TVec p)
    (p : M) (x v : ℝ → SpaceTimeModel) (ρ : ℝ → ℝ) (t : ℝ)
    (hxT : x (ρ t) ∈ (extChartAt STModel p).target)
    (hDiff : ∀ j, (extChartAt STModel p).symm (x (ρ t)) ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O j)
        (extChartAt STModel j ((extChartAt STModel p).symm (x (ρ t)))))
    (hSym : ∀ j y u w, H.originalAuxiliaryNullMetric O j y u w =
      H.originalAuxiliaryNullMetric O j y w u)
    (hPos : 0 < H.originalAuxiliaryNullMetric O p (x (ρ t)) (v (ρ t)) (v (ρ t)))
    (hρ : HasDerivAt ρ ((Real.sqrt
      (H.originalAuxiliaryNullMetric O p (x (ρ t)) (v (ρ t)) (v (ρ t))))⁻¹) t)
    (hx : HasDerivAt x (v (ρ t)) (ρ t))
    (hv : HasDerivAt v (-chartGamma (coordTensor H.g p) (x (ρ t)) (v (ρ t)) (v (ρ t))) (ρ t)) :
    let a := fun s => Real.sqrt (H.originalAuxiliaryNullMetric O p (x s) (v s) (v s))
    let c := fun τ => phaseOut p (x (ρ τ),(a (ρ τ))⁻¹ • v (ρ τ))
    H.OriginalNormalizedNullAt O c t ∧
      H.originalAuxiliaryNullMetric O p (phaseIn p (c t)).1 (phaseIn p (c t)).2 (phaseIn p (c t)).2 = 1 := by
  dsimp only
  let A := H.originalAuxiliaryNullMetric O p
  let a := fun s => Real.sqrt (A (x s) (v s) (v s))
  let Z : ℝ → GeodesicState := fun τ => (x (ρ τ),(a (ρ τ))⁻¹ • v (ρ τ))
  let c := phaseOut p ∘ Z
  have hAp := hDiff p ((extChartAt STModel p).map_target hxT)
  rw [(extChartAt STModel p).right_inv hxT] at hAp
  obtain ⟨hZ,hUnit⟩ := horizon_actual_affine_inverse_gives_auxiliary_null_jet
    (coordTensor H.g p) A x v ρ t hAp (hSym p _) hPos hρ hx hv
  have he : ∀ᶠ s in 𝓝 t, (Z s).1 ∈ (extChartAt STModel p).target :=
    hZ.continuousAt.fst.eventually ((isOpen_extChartAt_target p).eventually_mem hxT)
  have hEq : (phaseIn p ∘ c) =ᶠ[𝓝 t] Z := by
    filter_upwards [he] with s hs
    exact phaseIn_out p hs
  have hEq₀ : phaseIn p (c t) = Z t := hEq.eq_of_nhds
  have hXt : ContinuousAt (fun s => x (ρ s)) t := hZ.continuousAt.fst
  have heX : ContinuousAt (extChartAt STModel p).symm (x (ρ t)) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hxT)
  have hCc := heX.tendsto.comp hXt.tendsto
  have hC : ContinuousAt (Prod.fst ∘ c) t := hCc
  have hSource : (c t).1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hxT
  have hU : A (phaseIn p (c t)).1 (phaseIn p (c t)).2 (phaseIn p (c t)).2 = 1 := by
    rw [hEq₀]
    exact hUnit
  refine ⟨H.original_normalized_null_at_change_charts O c t p hC hSource ?_ ?_ ?_ ?_, hU⟩
  · intro j hj
    exact hDiff j hj
  · exact fun j u w => hSym j _ u w
  · rw [hU]
    exact zero_lt_one
  · rw [hEq₀]
    exact hZ.congr_of_eventuallyEq hEq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_phase_from_affine_aux_inverse_at_point
