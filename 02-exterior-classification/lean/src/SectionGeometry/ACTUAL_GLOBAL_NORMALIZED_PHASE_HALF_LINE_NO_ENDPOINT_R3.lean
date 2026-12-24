import TOD4_S1_ACTUAL_GLOBAL_ORIGINAL_NULL_PHASE_SAME_CURVE_GLUE_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A real positive time translation preserves the pointwise exact
original geodesic phase ODE. This allows the whole compact orbit
criterion to start at a fixed interior time, with no endpoint
differentiability assumption for the rough compact limit. -/
theorem ClassificationInput.actualS1_original_normalized_null_phase_translates_exactly
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M)→TVec x)
    (c : ℝ→M×SpaceTimeModel) (t a : ℝ)
    (N : H.OriginalNormalizedNullAt O c (t+a)) :
    H.OriginalNormalizedNullAt O (fun s=>c (s+a)) t := by
  let e := fun s : ℝ=>s+a
  have X : HasDerivAt e 1 t := by
    simpa only [e,id_eq] using (hasDerivAt_id t).add_const a
  have Nbase : ContinuousAt (Prod.fst∘c) (e t) := N.1
  have base : ContinuousAt ((Prod.fst∘c)∘e) t := Nbase.comp X.continuousAt
  refine ⟨base,?_⟩
  intro p P
  have D := (N.2 p P).scomp t X
  change HasDerivAt ((phaseIn p∘c)∘e)
    (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
      (phaseIn p (c (e t)))) t
  simpa only [one_smul] using D
/-- All local physical phase germs of one compact rough arclength path
give a single actual positive half-line (including the initial state),
with the same base path shifted by exactly one auxiliary time unit. -/
theorem ClassificationInput.actualS1_same_arclength_path_gives_complete_positive_physical_phase
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M)→TVec x)
    (γ : ℝ→M) (K : Set M)
    (localPhase : ∀ t>0,∃ c : ℝ→M×SpaceTimeModel,
      (∀ᶠ s in 𝓝 t,H.OriginalNormalizedNullAt O c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 t]γ) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1=γ (t+1)) ∧
      (∀ t≥0,H.OriginalNormalizedNullAt O c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) := by
  obtain ⟨c,J⟩ := H.actualS1_original_normalized_arc_phases_glue_on_same_curve
    O γ (Ioi 0) isOpen_Ioi K localPhase
  let d := fun t=>c (t+1)
  have pos (t : ℝ) (T : 0≤t) : t+1∈Ioi (0:ℝ) := by change (0:ℝ)<t+1; linarith only [T]
  exact ⟨d,fun t T=>(J _ (pos t T)).1,
    fun t T=>H.actualS1_original_normalized_null_phase_translates_exactly O c t 1 (J _ (pos t T)).2.1,
    fun t T=>(J _ (pos t T)).2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_normalized_null_phase_translates_exactly
#print axioms EMClassification.ClassificationInput.actualS1_same_arclength_path_gives_complete_positive_physical_phase
