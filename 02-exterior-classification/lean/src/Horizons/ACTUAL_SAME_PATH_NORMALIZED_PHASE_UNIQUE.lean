import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Local normalized null lifts of the same original base path have
the very same tangent vector. This forces agreement in overlapping
written phase charts without identifying raw tangent labels across
different original base points. -/
theorem ClassificationInput.original_normalized_null_lifts_same_tangent
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (c d : ℝ → M × SpaceTimeModel) (t : ℝ)
    (hc : H.OriginalNormalizedNullAt O c t) (hd : H.OriginalNormalizedNullAt O d t)
    (hBase : (Prod.fst ∘ c) =ᶠ[𝓝 t] (Prod.fst ∘ d)) :
    c t = d t := by
  let p := (c t).1
  have hPoint : (c t).1 = (d t).1 := hBase.eq_of_nhds
  have hp : (c t).1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hp' : (d t).1 ∈ (extChartAt STModel p).source := by rw [←hPoint]; exact hp
  have hC := (hc.2 p hp).fst
  have hD := (hd.2 p hp').fst
  have hCc : HasDerivAt (fun s => extChartAt STModel p (c s).1) (phaseIn p (c t)).2 t := hC
  have hDd : HasDerivAt (fun s => extChartAt STModel p (d s).1) (phaseIn p (d t)).2 t := hD
  have hG : (fun s => extChartAt STModel p (c s).1) =ᶠ[𝓝 t]
      (fun s => extChartAt STModel p (d s).1) :=
    hBase.mono (fun s h => congrArg (extChartAt STModel p) h)
  have hSecond := hCc.unique (hDd.congr_of_eventuallyEq hG)
  have hFirst : (phaseIn p (c t)).1 = (phaseIn p (d t)).1 :=
    congrArg (extChartAt STModel p) hPoint
  exact (phaseOut_in p hp).symm.trans ((congrArg (phaseOut p) (Prod.ext hFirst hSecond)).trans (phaseOut_in p hp'))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normalized_null_lifts_same_tangent
