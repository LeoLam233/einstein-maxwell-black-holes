import TOD2_NORM_ORIGINAL_ACTUAL_LOWER_CONE_AT_END_R2
import TOD2_NORM_TRUE_CUT_STATIONARY_BLOCK_R3

/-! The same physical lapse f and shift b of C30R (2.3),
read on the original cut. The future coefficient is -T₀,
so N²=f+h⁻¹(b,b) is exact before any null alignment. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normOriginalActualLapseSquare
    (H : ClassificationInput (M:=M) (S:=S)) (x : E) : ℝ :=
  let p := H.selectedEnd.ι x
  (-(H.g p (H.T p) (H.T p)))

def ClassificationInput.normOriginalActualStationaryShift
    (H : ClassificationInput (M:=M) (S:=S)) (x : E) (i : Ix3) : ℝ :=
  H.normOriginalGlobalKillingRows x i.succ

theorem ClassificationInput.norm_original_actual_KID_lapse_shift_relation
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→
      let f := H.normOriginalActualLapseSquare x
      let b := H.normOriginalActualStationaryShift x
      let N := -H.normOriginalGlobalKillingRows x 0
      0<f ∧ 0<N ∧ N^2=f+∑i:Ix3,∑j:Ix3,((H.endMetric x)⁻¹) i j*b i*b j := by
  obtain ⟨R,hR,P⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx=>?_⟩
  intro f b n
  let p := H.selectedEnd.ι x
  let G := coordTensor H.g p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p x
  let W := chartForward p p (H.T p)
  let e : Ix4→F := Fin.cases N (fun a=>(fderiv ℝ j x) (endUnitAxis a))
  let z := H.normOriginalGlobalKillingRows x
  obtain ⟨_,xO,out,dom,inv,_⟩ := P x hx
  have hd := dom x xO
  have xfar := out x xO
  have ht : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hd
  let conn := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (j x) ht
  obtain ⟨normal,ortho⟩ := H.norm_same_written_end_normal_unit_and_ortho p xfar hd
  have r (a : Ix4) : z a=chartB G (j x) W (e a) := by
    have z₀ := H.chartPair p hd (H.T p) (H.normOriginalGlobalCutFrame x a)
    have v := H.norm_original_GlobalFrame_written_exact p x xfar hd a
    change chartB G (j x) W (chartForward p p (H.normOriginalGlobalCutFrame x a))=z a at z₀
    rw [v] at z₀
    exact z₀.symm
  have phys : chartB G (j x) W W=H.g p (H.T p) (H.T p) := H.chartPair p hd (H.T p) (H.T p)
  have q := norm_original_Lorentz_pair_in_lower_cut_components G j H.endMetric x N W conn normal ortho
    (H.endMetric_germ p xfar hd).self_of_nhds (inv x xO)
  have t : z=(fun a=>chartB G (j x) W (e a)) := funext r
  have q₁ : chartB G (j x) W W=normOriginalLowerConePair (H.endMetric x)⁻¹
      (fun a=>chartB G (j x) W (e a)) := q
  have q₂ := phys.symm.trans (q₁.trans (congrArg (normOriginalLowerConePair (H.endMetric x)⁻¹) t.symm))
  have w : f= -(-(z 0)*(z 0)+∑i:Ix3,∑j:Ix3,((H.endMetric x)⁻¹) i j*b i*b j) := by
    have eq := congrArg Neg.neg q₂
    dsimp only [f,ClassificationInput.normOriginalActualLapseSquare,normOriginalLowerConePair,b,
      ClassificationInput.normOriginalActualStationaryShift]
    exact eq
  refine ⟨neg_pos.mpr (H.future_tail x xfar).1,H.actualFarNormalTimeCoeff_pos x xfar,?_⟩
  change (-z 0)^2=f+∑i:Ix3,∑j:Ix3,((H.endMetric x)⁻¹) i j*b i*b j
  nlinarith only [w]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_actual_KID_lapse_shift_relation

