import C30RTod5TheOriginalLorentzMetricAndItsActualPressurePayTheTrueUniformEllipticSymbolFromItsOwnMeasuredSpatialShear
import C30RTod5TheBoundedActualExtremeMetricAndInverseWithTheirOwnPressureMarginLiveInOneCompactOriginalConormalPriceBook

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "S" => Tod5PhysicalMatrixAndGraphSlope
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "M3" => Matrix Ix3 Ix3 ℝ

def c30rTod5SamePhysicalInducedGram (q:S):M3:=
  actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric q.1 (fun i=>q.2 i))

/-- Read the induced Gram of the actual spacetime metric and the actual
first slope; its bound follows on the same compact price book, without
assuming a further estimate on a different section or induced matrix. -/
theorem c30rTod5_the_whole_same_physical_matrix_conormal_book_bounds_its_own_induced_spatial_matrix_of_each_actual_tilt
    (K:Set S)(Kc:IsCompact K):
    ∃B≥0,∀q∈K,‖c30rTod5SamePhysicalInducedGram q‖≤B:=by
  let g:S→M4:=Prod.fst
  let A:S→M4:=fun q=>actualFillingHeightShear (fun i=>q.2 i)
  let p(i:Ix3)(q:S):ℝ:=q.2 i
  let proj(i j:Ix4):M4→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
  have gc(i j:Ix4):Continuous (fun q:S=>g q i j):=(proj i j).continuous.comp continuous_fst
  have pt(i:Ix3):Continuous (p i):=
    (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).continuous.comp continuous_snd
  have pc(j:Ix4):Continuous (fun q:S=>actualFillingGraphSlopeCovector (fun i=>q.2 i) j):=by
    refine Fin.cases ?_ (fun k=>?_ ) j
    · exact continuous_const
    · exact pt k
  have ac(i j:Ix4):Continuous (fun q:S=>A q i j):=by
    simp only [A,actualFillingHeightShear,actualRankA,Matrix.add_apply,rankTerm_slot,div_one]
    exact continuous_const.add (continuous_const.mul (pc j))
  have pr(i j:Ix4):Continuous (fun q:S=>((A q).transpose*g q*A q) i j):=by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact continuous_finset_sum _ (fun k _=>
      (continuous_finset_sum _ (fun l _=>(ac l i).mul (gc l k))).mul (ac k j))
  have hc:Continuous c30rTod5SamePhysicalInducedGram:=by
    change Continuous (fun q:S=>(fun i j:Ix3=>c30rTod5SamePhysicalInducedGram q i j))
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    first
    | change Continuous (fun q:S=>((1:ℝ) • ((A q).transpose*g q*A q)) i.succ j.succ)
      simpa only [one_smul] using pr i.succ j.succ
    | simpa only [c30rTod5SamePhysicalInducedGram,actualFillingAdaptedSpatialMetric,actualFillingGraphShearedMetric,
        actualRankMetric,Matrix.submatrix_apply,one_smul,A,g] using pr i.succ j.succ
  obtain ⟨B,bd⟩:=Kc.bddAbove_image hc.norm.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun q hq=>(bd (mem_image_of_mem _ hq)).trans (le_max_right _ _)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_same_physical_matrix_conormal_book_bounds_its_own_induced_spatial_matrix_of_each_actual_tilt
