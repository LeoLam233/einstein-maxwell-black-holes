import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3
import integration_tod3.SpinActualNativeGreenIntegral

/-! Actual derivative of F(x,u,Du) on a smooth approximation of
the original graph. The last sum uses the genuine second
coordinate derivatives of that same approximate function. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_fullJet_linear_three_slots
    (D : ActualGraphFullJet→L[ℝ]ℝ) (e q : SpaceModel) (w : ℝ) :
    D (e,w,q)=D (e,0,0)+w*D (0,1,0)+
      ∑ j : Ix3,D (0,0,endUnitAxis j)*q j := by
  have hJ : (e,w,q)=(e,0,0)+w • ((0,1,0):ActualGraphFullJet)+
      ∑ j : Ix3,q j • ((0,0,endUnitAxis j):ActualGraphFullJet) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.fst_sum,Prod.snd_sum]
      · simp [Prod.snd_sum,sum_smul_endUnitAxis]
  conv_lhs => rw [hJ,map_add,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def actualGraphWrittenDualCLM : (SpaceModel→L[ℝ]ℝ)→L[ℝ]SpaceModel :=
  (show (SpaceModel→L[ℝ]ℝ)→ₗ[ℝ]SpaceModel from
    { toFun := horizonWrittenDualVector
      map_add' := fun D E=>by
        simpa only [one_smul] using horizon_written_dual_vector_add_smul D E 1 1
      map_smul' := fun a D=>by
        change horizonWrittenDualVector (a • D)=a • horizonWrittenDualVector D
        simpa only [smul_zero,add_zero,horizon_written_dual_vector_zero] using
          horizon_written_dual_vector_add_smul D 0 a 0 }).mkContinuous 1
    (fun D=>by
      change ‖horizonWrittenDualVector D‖≤1*‖D‖
      simpa only [one_mul] using (horizon_written_dual_vector_norm D).le)

theorem actualGraph_same_smooth_jet_chain
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) (hF : DifferentiableAt ℝ F (actualGraphFullJetDisplay u x))
    (hu : DifferentiableAt ℝ u x) (hDu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    let e := endUnitAxis i
    let D := fderiv ℝ F (actualGraphFullJetDisplay u x)
    fderiv ℝ (F ∘ actualGraphFullJetDisplay u) x e =
      D (e,0,0)+fderiv ℝ u x e*D (0,1,0)+
        ∑ j : Ix3,D (0,0,endUnitAxis j)*
          (fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis j)) x e) := by
  intro e D
  have C : HasFDerivAt (fun y : SpaceModel=>horizonWrittenDualVector (fderiv ℝ u y))
      (actualGraphWrittenDualCLM.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    actualGraphWrittenDualCLM.hasFDerivAt.comp x hDu.hasFDerivAt
  have J : HasFDerivAt (actualGraphFullJetDisplay u)
      ((ContinuousLinearMap.id ℝ SpaceModel).prod
        ((fderiv ℝ u x).prod (actualGraphWrittenDualCLM.comp (fderiv ℝ (fderiv ℝ u) x)))) x :=
    (hasFDerivAt_id x).prodMk (hu.hasFDerivAt.prodMk C)
  rw [(hF.hasFDerivAt.comp x J).fderiv]
  change D (e,fderiv ℝ u x e,horizonWrittenDualVector (fderiv ℝ (fderiv ℝ u) x e))=_
  rw [actualGraph_fullJet_linear_three_slots]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (fderiv ℝ (fderiv ℝ u) x e) ((EuclideanSpace.basisFun Ix3 ℝ) j)=_
  rw [←endUnitAxis_basis]
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L e)
    (((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)).hasFDerivAt).comp x hDu.hasFDerivAt).fderiv.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_fullJet_linear_three_slots
#print axioms EMClassification.Tod4.actualGraph_same_smooth_jet_chain
