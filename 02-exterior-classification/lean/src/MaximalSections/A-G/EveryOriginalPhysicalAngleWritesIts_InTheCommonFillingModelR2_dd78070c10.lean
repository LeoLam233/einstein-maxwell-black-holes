import C30RTod5TheCanonicalOriginalOrbitCoreChartsSupplyTheirExactNativeFillingEntriesR3

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Y X E:Type*}[TopologicalSpace Y][NormedAddCommGroup X][NormedSpace ℝ X]
 [NormedAddCommGroup E][NormedSpace ℝ E][ChartedSpace X Y][IsManifold 𝓘(ℝ,X) ∞ Y]

/-- This is a restriction of the very same physical angular atlas.
The target is written in the common two-dimensional vector space;
the original angle as a point of its real cut does not change. -/
def c30rTod5WriteTheOriginalAngularChartInTheCommonFillingModel
    (L:X≃L[ℝ]E)(y:Y):OpenPartialHomeomorph Y E :=
  let A:OpenPartialHomeomorph Y X:=
    {toPartialEquiv:= extChartAt 𝓘(ℝ,X) y
     open_source:=isOpen_extChartAt_source y
     open_target:=isOpen_extChartAt_target y
     continuousOn_toFun:=by
       have s:ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (extChartAt 𝓘(ℝ,X) y) (extChartAt 𝓘(ℝ,X) y).source:=by
         intro z hz
         exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hz)).contMDiffWithinAt
       exact s.continuousOn
     continuousOn_invFun:=(contMDiffOn_extChartAt_symm (I:=𝓘(ℝ,X)) (n:=∞) y).continuousOn}
  A.trans L.toHomeomorph.toOpenPartialHomeomorph

theorem c30rTod5_the_real_angular_room_in_the_common_filling_model_keeps_its_original_domain_and_both_of_its_smooth_directions
    (L:X≃L[ℝ]E)(y:Y):
    let e:=c30rTod5WriteTheOriginalAngularChartInTheCommonFillingModel L y
    e.source=(extChartAt 𝓘(ℝ,X) y).source ∧ y∈e.source ∧
      ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,X) ∞ e.symm e.target:=by
  intro e
  have es:e.source=(extChartAt 𝓘(ℝ,X) y).source:=by
    ext z
    change (z∈(extChartAt 𝓘(ℝ,X) y).source∧(extChartAt 𝓘(ℝ,X) y) z∈(univ:Set X))↔_
    simp
  refine ⟨es,es.symm ▸ mem_extChartAt_source y,?_,?_⟩
  · have s:ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (extChartAt 𝓘(ℝ,X) y) (extChartAt 𝓘(ℝ,X) y).source:=by
      intro z hz
      exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hz)).contMDiffWithinAt
    change ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ (L∘extChartAt 𝓘(ℝ,X) y) e.source
    rw [es]
    exact L.contDiff.contMDiff.comp_contMDiffOn s
  · have ext:=contMDiffOn_extChartAt_symm (I:=𝓘(ℝ,X)) (n:=∞) y
    change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,X) ∞ (((extChartAt 𝓘(ℝ,X) y).symm : X→Y)∘(L.symm : E→X)) e.target
    exact ext.comp L.symm.contDiff.contMDiff.contMDiffOn (fun z hz=>hz.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5WriteTheOriginalAngularChartInTheCommonFillingModel
#print axioms EMClassification.Tod4.c30rTod5_the_real_angular_room_in_the_common_filling_model_keeps_its_original_domain_and_both_of_its_smooth_directions
