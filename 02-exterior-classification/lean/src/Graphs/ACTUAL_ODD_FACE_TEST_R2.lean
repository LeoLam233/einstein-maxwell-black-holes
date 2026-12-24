import TOD4_SCHAUDER_NEWTON_ACTUAL_REFLECTION_R3
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

/-! The original compact-face involution on the real spatial
graph chart. A whole test is reflected to the odd difference on
the original half, with every true first-order slot and its
zeroth-order source keeping the sign from C30R L4037. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceSign (i : Ix3) : ℝ := if i=0 then -1 else 1
def actualGraphFaceReflect : SpaceModel ≃ₗᵢ[ℝ] SpaceModel :=
  graphSignedPermIsometry (Equiv.refl Ix3) actualGraphFaceSign
    (fun i=>by unfold actualGraphFaceSign; split <;> norm_num)

theorem actualGraphFaceReflect_slot (x : SpaceModel) (i : Ix3) :
    actualGraphFaceReflect x i=actualGraphFaceSign i*x i := rfl

theorem actualGraphFaceReflect_sq (i : Ix3) : actualGraphFaceSign i*actualGraphFaceSign i=1 := by
  unfold actualGraphFaceSign
  split <;> norm_num

theorem actualGraphFaceReflect_involutive : Function.Involutive actualGraphFaceReflect := by
  intro x
  apply PiLp.ext
  intro i
  rw [actualGraphFaceReflect_slot,actualGraphFaceReflect_slot,←mul_assoc,actualGraphFaceReflect_sq,one_mul]

theorem actualGraphFaceReflect_axis (i : Ix3) :
    actualGraphFaceReflect (endUnitAxis i)=actualGraphFaceSign i • endUnitAxis i := by
  apply PiLp.ext
  intro j
  rw [actualGraphFaceReflect_slot]
  change actualGraphFaceSign j*(endUnitAxis i j)=actualGraphFaceSign i*(endUnitAxis i j)
  by_cases h : j=i
  · subst j
    rfl
  · have e : endUnitAxis i j=0 := by simp [endUnitAxis,Ne.symm h]
    rw [e,mul_zero,mul_zero]

theorem actualGraphFaceReflect_actual_odd_test
    (F : SpaceModel→Ix3→ℝ) (G ψ : SpaceModel→ℝ) (hψ : Differentiable ℝ ψ)
    (hF : ∀ x i,F (actualGraphFaceReflect x) i= -(actualGraphFaceSign i)*F x i)
    (hG : ∀ x,G (actualGraphFaceReflect x)= -G x) (x : SpaceModel) :
    stationaryGraphWeakIntegrand F G ψ x+
      stationaryGraphWeakIntegrand F G ψ (actualGraphFaceReflect x)=
    stationaryGraphWeakIntegrand F G (fun y=>ψ y-ψ (actualGraphFaceReflect y)) x := by
  let L := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have dJ : HasFDerivAt (fun y=>actualGraphFaceReflect y) L x := L.hasFDerivAt
  have D : HasFDerivAt (fun y=>ψ y-ψ (actualGraphFaceReflect y))
      (fderiv ℝ ψ x-(fderiv ℝ ψ (actualGraphFaceReflect x)).comp L) x :=
    (hψ x).hasFDerivAt.sub ((hψ (actualGraphFaceReflect x)).hasFDerivAt.comp x dJ)
  unfold stationaryGraphWeakIntegrand
  rw [D.fderiv]
  simp_rw [sub_apply,ContinuousLinearMap.comp_apply,hF,hG]
  have dl (i : Ix3) : L (endUnitAxis i)=actualGraphFaceSign i • endUnitAxis i :=
    actualGraphFaceReflect_axis i
  simp_rw [dl,map_smul,smul_eq_mul]
  let A := fun i : Ix3=>F x i*fderiv ℝ ψ x (endUnitAxis i)
  let B := fun i : Ix3=>(-actualGraphFaceSign i*F x i)*fderiv ℝ ψ (actualGraphFaceReflect x) (endUnitAxis i)
  let C := fun i : Ix3=>F x i*(fderiv ℝ ψ x (endUnitAxis i)-
    actualGraphFaceSign i*fderiv ℝ ψ (actualGraphFaceReflect x) (endUnitAxis i))
  change ((∑ i,A i)+G x*ψ x)+((∑ i,B i)+(-G x*ψ (actualGraphFaceReflect x)))=
    (∑ i,C i)+G x*(ψ x-ψ (actualGraphFaceReflect x))
  have H : (∑ i : Ix3,(A i+B i))=(∑ i : Ix3,C i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold A B C
    ring
  rw [show ((∑ i,A i)+G x*ψ x)+((∑ i,B i)+(-G x*ψ (actualGraphFaceReflect x)))=
    ((∑ i,A i)+(∑ i,B i))+(G x*ψ x-G x*ψ (actualGraphFaceReflect x)) by ring,
    ←Finset.sum_add_distrib,H]
  ring
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceReflect_slot
#print axioms EMClassification.Tod4.actualGraphFaceReflect_involutive
#print axioms EMClassification.Tod4.actualGraphFaceReflect_axis
#print axioms EMClassification.Tod4.actualGraphFaceReflect_actual_odd_test
