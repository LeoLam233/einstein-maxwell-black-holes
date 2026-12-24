import NULL_AREA_RAY_EXHAUSTION_R5
import RAY_ACTUAL_OPEN_PARAMETERS

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {t : ℝ}

/-- The original open generator is exhausted by nonnegative closed
affine truncations; every positive truncation is genuinely admitted. -/
theorem actualRay_monotone_truncations (hs : H.GoodSphere R) (a : ActualEndUnitSphere) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ n, 0 ≤ r n) ∧
      (∀ n, r n = 0 ∨ H.admittedRay x₀ hR t a (r n)) ∧
        (⋃ n, Ioc 0 (r n)) = {s : ℝ | (s,a) ∈ H.openRayParameters x₀ hR t} := by
  let c := H.physicalRayCut x₀ hR t a
  have hd (s : ℝ) (h₀ : 0 < s) (hsc : ENNReal.ofReal s < c) :
      ∃ q : ℚ, s < (q:ℝ) ∧ ENNReal.ofReal (q:ℝ) < c := by
    obtain ⟨s',hs',had⟩ := (physicalRayCut_open hs h₀).mp hsc
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs'
    exact ⟨q,hq,(physicalRayCut_open hs (h₀.trans hq)).mpr ⟨s',hq',had⟩⟩
  obtain ⟨r,hm,hn,hr,he⟩ := rayCut_exists_real_monotone_exhaustion c hd
  refine ⟨r,hm,hn,fun n => ?_,he⟩
  rcases eq_or_lt_of_le (hn n) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (physicalRayCut_open_admitted hs hpos ((hr n).resolve_left hpos.ne'))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_monotone_truncations
