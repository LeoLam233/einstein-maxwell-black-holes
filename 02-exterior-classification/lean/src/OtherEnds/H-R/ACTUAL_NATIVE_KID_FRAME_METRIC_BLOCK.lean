import TOD2_ANY_END_KID_TRUE_FIXED_COVECTOR_RAISE_R4
import TOD4_LORENTZ_HODGE_SQUARE_R6
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original AF cut frame contains the physical normal and the
three original Cartesian legs, with no auxiliary metric change. -/
def OriginalKIDEndContext.actualOtherEndNativeFrameMetric
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  fun a b => Q.raw.g (Q.selectedEnd.ι x) (Q.normOriginalGlobalCutFrame x a)
    (Q.normOriginalGlobalCutFrame x b)

def otherEndNormalCutBlock (A : Matrix Ix3 Ix3 ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i => Fin.cases (Fin.cases (-1) (fun _ => 0)) (fun j => Fin.cases 0 (A j)) i

theorem OriginalKIDEndContext.actual_other_end_native_metric_is_original_cut_block
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.R, ∀ x : SpaceModel, R < ‖x‖ →
      Q.actualOtherEndNativeFrameMetric x = otherEndNormalCutBlock (Q.endMetric x) := by
  obtain ⟨R,R₀,Box⟩ := Q.norm_original_far_selected_chart_supply
  refine ⟨R,(le_max_left _ _).trans R₀,?_⟩
  intro x hx
  let p := Q.selectedEnd.ι x
  have hFar : Q.R < ‖x‖ := ((le_max_left _ _).trans R₀).trans_lt hx
  obtain ⟨Oopen,xO,out,dom,inv,_⟩ := Box x hx
  let O := anyEnd_normEndTailGerm Q p R
  have ps := dom x xO
  have geo := Q.norm_original_cut_geometry_actual_germ p O Oopen out dom inv x xO
  have hN := Q.selectedEnd.normal_actual x (Q.beyond_original_radius.trans hFar)
  have hRead (i k : Ix3) : Q.actualOtherEndNativeFrameMetric x i.succ k.succ = Q.endMetric x i k := by
    have h := geo.spatial i k
    have hJ (j : Ix3) : chartForward p p (Q.normOriginalGlobalCutFrame x j.succ) =
        fderiv ℝ (Q.endMap p) x (endUnitAxis j) :=
      Q.norm_original_GlobalFrame_written_exact p x hFar ps j.succ
    have hP := Q.raw.chartPair p ps (Q.normOriginalGlobalCutFrame x i.succ) (Q.normOriginalGlobalCutFrame x k.succ)
    change chartB (coordTensor Q.raw.g p) (Q.endMap p x) (chartForward p p (Q.normOriginalGlobalCutFrame x i.succ))
      (chartForward p p (Q.normOriginalGlobalCutFrame x k.succ)) = _ at hP
    rw [hJ,hJ] at hP
    exact hP.symm.trans h.symm
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a
  · exact Fin.cases hN.1 (fun i => hN.2.2 (endUnitAxis i)) b
  · exact Fin.cases ((actualMetric_symmetry Q.raw.g Q.raw.lorentz p _ _).trans
      (hN.2.2 (endUnitAxis i))) (fun j => hRead i j) b

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_other_end_native_metric_is_original_cut_block
