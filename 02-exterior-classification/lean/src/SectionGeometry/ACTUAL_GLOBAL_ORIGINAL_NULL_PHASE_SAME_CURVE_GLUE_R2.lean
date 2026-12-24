import TOD6_HORIZON_ACTUAL_SAME_PATH_NORMALIZED_PHASE_UNIQUE
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_PHYSICAL_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualS1_normalized_null_evolution_congr_on_physical_phase_germ
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M)→TVec x)
    (c d : ℝ→M×SpaceTimeModel) (t : ℝ)
    (hc : H.OriginalNormalizedNullAt O c t) (h : d=ᶠ[𝓝 t] c) :
    H.OriginalNormalizedNullAt O d t := by
  have e : d t=c t := h.eq_of_nhds
  have E : (Prod.fst∘d)=ᶠ[𝓝 t](Prod.fst∘c) := h.mono (fun _ S=>congrArg Prod.fst S)
  refine ⟨hc.1.congr E.symm,?_⟩
  intro p P
  have P' : (c t).1∈(extChartAt STModel p).source := by rw [←e]; exact P
  rw [e]
  exact (hc.2 p P').congr_of_eventuallyEq (h.mono (fun _ S=>congrArg (phaseIn p) S))

/-- The original phase is uniquely determined by the same physical
arclength-parametrized path. Thus true local normalized phases glue
on the genuine whole time domain, without identifying raw labels
across different spacetime points. -/
theorem ClassificationInput.actualS1_original_normalized_arc_phases_glue_on_same_curve
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M)→TVec x)
    (γ : ℝ→M) (U : Set ℝ) (Uo : IsOpen U) (K : Set M)
    (localPhase : ∀ t∈U,∃ c : ℝ→M×SpaceTimeModel,
      (∀ᶠ s in 𝓝 t,H.OriginalNormalizedNullAt O c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 t]γ) :
    ∃ c : ℝ→M×SpaceTimeModel,∀ t∈U,(c t).1=γ t ∧
      H.OriginalNormalizedNullAt O c t ∧
      (⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K := by
  classical
  have E (t : ℝ) : ∃ c : ℝ→M×SpaceTimeModel,t∈U→
      (∀ᶠ s in 𝓝 t,H.OriginalNormalizedNullAt O c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 t]γ := by
    by_cases T : t∈U
    · obtain ⟨c,CH⟩ := localPhase t T
      exact ⟨c,fun _=>CH⟩
    · exact ⟨fun s=>(γ s,0),fun T' => (T T').elim⟩
  choose q Q using E
  let c := fun t=>q t t
  refine ⟨c,?_⟩
  intro t T
  have p := Q t T
  have near : ∀ᶠ s in 𝓝 t,s∈U ∧ H.OriginalNormalizedNullAt O (q t) s := by
    filter_upwards [(Uo.mem_nhds T),p.1] with s S P
    exact ⟨S,P.1⟩
  have ep : ∀ᶠ s in 𝓝 t,c s=q t s := by
    filter_upwards [near,p.2.eventually_nhds] with s S E'
    have E₀ : (Prod.fst∘q t)=ᶠ[𝓝 s] γ := E'
    have e := Q s S.1
    exact H.original_normalized_null_lifts_same_tangent O (q s) (q t) s
      (e.1.self_of_nhds).1 S.2 (e.2.trans E₀.symm)
  exact ⟨p.2.eq_of_nhds,H.actualS1_normalized_null_evolution_congr_on_physical_phase_germ
    O (q t) c t (p.1.self_of_nhds).1 ep,(p.1.self_of_nhds).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_normalized_null_evolution_congr_on_physical_phase_germ
#print axioms EMClassification.ClassificationInput.actualS1_original_normalized_arc_phases_glue_on_same_curve
