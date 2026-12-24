import TOD4_GRAPH_ACTUAL_ODD_FACE_TEST_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3

/-! Exact parity from reflection invariance of the original
volume Lagrangian. It determines both affine test flux and
Euler source in the true spacelike graph chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceJetReflect (J : ActualGraphFullJet) : ActualGraphFullJet :=
  (actualGraphFaceReflect J.1,-J.2.1,-actualGraphFaceReflect J.2.2)

def actualGraphFaceJetReflectCLM : ActualGraphFullJet→L[ℝ]ActualGraphFullJet :=
  (actualGraphFaceReflect.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ SpaceModel (ℝ×SpaceModel))).prod
  (((-(ContinuousLinearMap.fst ℝ ℝ SpaceModel)).comp
      (ContinuousLinearMap.snd ℝ SpaceModel (ℝ×SpaceModel))).prod
    ((-actualGraphFaceReflect.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp
        (ContinuousLinearMap.snd ℝ SpaceModel (ℝ×SpaceModel)))))

theorem actualGraphFaceJetReflectCLM_read (J : ActualGraphFullJet) :
    actualGraphFaceJetReflectCLM J=actualGraphFaceJetReflect J := rfl

theorem actualGraphFaceJetReflect_normal_slot (j : Ix3) :
    actualGraphFaceJetReflectCLM (0,0,endUnitAxis j)=-(actualGraphFaceSign j) •
      ((0:SpaceModel),(0:ℝ),endUnitAxis j) := by
  rw [actualGraphFaceJetReflectCLM_read,actualGraphFaceJetReflect,actualGraphFaceReflect_axis]
  simp

theorem actualGraphFaceJetReflect_height_slot :
    actualGraphFaceJetReflectCLM (0,1,0)=(-1:ℝ) • ((0:SpaceModel),(1:ℝ),(0:SpaceModel)) := by
  rw [actualGraphFaceJetReflectCLM_read,actualGraphFaceJetReflect]
  simp

theorem actualGraphFaceJetReflect_stationary_variation_parity
    (V : ActualGraphFullJet→ℝ) (J : ActualGraphFullJet)
    (reg : DifferentiableAt ℝ V (actualGraphFaceJetReflect J))
    (sym : V∘actualGraphFaceJetReflect=ᶠ[𝓝 J]V) :
    (∀ j,fderiv ℝ V (actualGraphFaceJetReflect J) (0,0,endUnitAxis j)=
      -(actualGraphFaceSign j)*fderiv ℝ V J (0,0,endUnitAxis j)) ∧
    fderiv ℝ V (actualGraphFaceJetReflect J) (0,1,0)= -fderiv ℝ V J (0,1,0) := by
  have h : HasFDerivAt actualGraphFaceJetReflect actualGraphFaceJetReflectCLM J :=
    actualGraphFaceJetReflectCLM.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall actualGraphFaceJetReflectCLM_read)
  have F := (reg.hasFDerivAt.comp J h).fderiv
  rw [sym.fderiv_eq] at F
  refine ⟨?_,?_⟩
  · intro j
    have e := congrArg (fun L : ActualGraphFullJet→L[ℝ]ℝ=>L (0,0,endUnitAxis j)) F
    rw [ContinuousLinearMap.comp_apply,actualGraphFaceJetReflect_normal_slot,map_smul,smul_eq_mul] at e
    have s := actualGraphFaceReflect_sq j
    calc
      _ = (actualGraphFaceSign j*actualGraphFaceSign j)*fderiv ℝ V (actualGraphFaceJetReflect J) (0,0,endUnitAxis j) := by rw [s,one_mul]
      _ = _ := by rw [e]; ring
  · have e := congrArg (fun L : ActualGraphFullJet→L[ℝ]ℝ=>L (0,1,0)) F
    rw [ContinuousLinearMap.comp_apply,actualGraphFaceJetReflect_height_slot,map_smul,smul_eq_mul] at e
    linarith only [e]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceJetReflectCLM_read
#print axioms EMClassification.Tod4.actualGraphFaceJetReflect_normal_slot
#print axioms EMClassification.Tod4.actualGraphFaceJetReflect_height_slot
#print axioms EMClassification.Tod4.actualGraphFaceJetReflect_stationary_variation_parity