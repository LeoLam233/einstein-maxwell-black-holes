
import TOD2_ANY_END_KID_20_R3
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME

/-! Raise only the actual spatial Killing components with the original
induced cut metric. The resulting lapse and shift are the unique
same-field physical decomposition, and the lapse does not depend on
whether this Killing vector is timelike. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def OriginalKIDEndContext.actualOriginalEndLapse (Q:OriginalKIDEndContext (M:=M) (S:=S)) (x:E) : ℝ :=
  -Q.normOriginalKIDValueVec x 0

def OriginalKIDEndContext.actualOriginalEndRaisedShift (Q:OriginalKIDEndContext (M:=M) (S:=S)) (x:E) : E :=
  WithLp.toLp 2 (((Q.endMetric x)⁻¹) *ᵥ (fun i:Ix3=>Q.normOriginalKIDValueVec x i.succ))

theorem OriginalKIDEndContext.actual_original_same_far_Killing_normal_and_raised_tangent_split
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R≥Q.R,∀ x:E,R<‖x‖→
      let p:=Q.selectedEnd.ι x
      let N:=Q.actualOriginalEndLapse x
      let Y:=Q.actualOriginalEndRaisedShift x
      let n:=Q.selectedEnd.normal x
      N= -Q.raw.g p (Q.raw.T p) n ∧
      Q.raw.T p=N • n+mfderiv CutModel STModel Q.selectedEnd.ι x Y := by
  obtain ⟨R,R0,Supply⟩:=Q.norm_original_far_selected_chart_supply
  refine ⟨R,(le_max_left _ _).trans R0,?_⟩
  intro x X p N Y n
  let j:=Q.endMap p
  let G:=coordTensor Q.raw.g p
  let w:=chartForward p p (Q.raw.T p)
  let U:=Q.normOriginalEndNormalWritten p x
  let T:=Q.normOriginalKIDValueVec
  let h:=Q.endMetric
  let e:Ix4→F:=Fin.cases U (fun i=>fderiv ℝ j x (endUnitAxis i))
  obtain ⟨ho,xO,out,dom,inv,_⟩:=Supply x X
  let O:=anyEnd_normEndTailGerm Q p R
  have hp := dom x xO
  have far := out x xO
  have ht : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let m:=actualMetricConnectionAt Q.raw.g Q.raw.g_smooth Q.raw.lorentz p (j x) ht
  let geom:=Q.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have Rw (a:Ix4) : T x a=chartB G (j x) w (e a) := by
    have r:=Q.raw.chartPair p hp (Q.raw.T p) (Q.normOriginalGlobalCutFrame x a)
    have A:=Q.norm_original_GlobalFrame_written_exact p x far hp a
    change chartB G (j x) w (chartForward p p (Q.normOriginalGlobalCutFrame x a))=T x a at r
    rw [A] at r
    exact r.symm
  let Z:=normTrueFrameUpper G j h x U w
  have E₀ : Z 0=N := by
    change -chartB G (j x) w (e 0)= -T x 0
    rw [Rw 0]
  have Es (i:Ix3) : Z i.succ=Y i := by
    change normCutRaisedTangential G j h x w i=(((h x)⁻¹) *ᵥ (fun a=>T x a.succ)) i
    unfold normCutRaisedTangential
    rw [show (fun a:Ix3=>chartB G (j x) w (fderiv ℝ j x (endUnitAxis a)))=(fun a:Ix3=>T x a.succ) from
      funext (fun a=>(Rw a.succ).symm)]
  have ex : w=∑ a:Ix4,Z a • e a :=
    norm_original_upper_components_expand_same_vector G j h x U w m
      geom.normal.self_of_nhds geom.orthogonal.self_of_nhds geom.spatial (inv x xO)
  have global (a:Ix4) : chartForward p p (Q.normOriginalGlobalCutFrame x a)=e a :=
    Q.norm_original_GlobalFrame_written_exact p x far hp a
  have read : chartForward p p (Q.raw.T p)=chartForward p p (∑ a:Ix4,Z a • Q.normOriginalGlobalCutFrame x a) := by
    rw [map_sum]
    simpa only [map_smul,global] using ex
  have back := congrArg (chartBackward p p) read
  rw [chartBackward_forward p p hp,chartBackward_forward p p hp] at back
  refine ⟨rfl,?_⟩
  rw [back,Fin.sum_univ_succ,E₀]
  change N • n+∑ i:Ix3,Z i.succ • mfderiv CutModel STModel Q.selectedEnd.ι x (endUnitAxis i) =
      N • n+mfderiv CutModel STModel Q.selectedEnd.ι x Y
  congr 1
  simp only [Es]
  let L : SpaceModel→L[ℝ]SpaceTimeModel := mfderiv CutModel STModel Q.selectedEnd.ι x
  change (∑ i:Ix3,Y i • L (endUnitAxis i))=L Y
  have H := (map_sum L (fun i:Ix3=>Y i • endUnitAxis i) Finset.univ).symm
  simpa only [map_smul,sum_smul_endUnitAxis] using H

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_original_same_far_Killing_normal_and_raised_tangent_split
