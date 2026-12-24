import TOD2_NORM_COLLAR_MIXED_PHYSICAL_QUANTITATIVE
import TOD2_NORM_ACTUAL_D_ENERGY_FROM_MEASURED_ROWS_R3

/-! The mixed estimate in the unscaled true collar is
the exact planar difference ∇D−C∇G used in the D energy.
No extension of the physical horizontal plane unknowns
or reweighted original solution is involved. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4690
set_option maxHeartbeats 4300000
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "d" => normTransverseActualDirectional
local notation "w" => normTransverseVerticalDirection
local notation "u" => normTransverseHorizDirection

theorem norm_actual_collar_D_G_mixed_is_intrinsic_planar
    (D G:U→ℝ) (C:U→Fin 2→Fin 2→ℝ) (x:X)
    (hD:DifferentiableAt ℝ D (0,x)) (hG:DifferentiableAt ℝ G (0,x)) :
    let P := fun x:X=>D (0,x)
    let Q := fun x:X=>G (0,x)
    let R := fun x:X=>normGrad P x-normTransverseAct (C (0,x)) (normGrad Q x)
    (R x).1=d (0,x) (u 0) D-∑j,C (0,x) 0 j*d (0,x) (u j) G ∧
    (R x).2=d (0,x) (u 1) D-∑j,C (0,x) 1 j*d (0,x) (u j) G := by
  intro P Q R
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have p : fderiv ℝ P x=(fderiv ℝ D (0,x)).comp I :=
    (hD.hasFDerivAt.comp x I.hasFDerivAt).fderiv
  have q : fderiv ℝ Q x=(fderiv ℝ G (0,x)).comp I :=
    (hG.hasFDerivAt.comp x I.hasFDerivAt).fderiv
  have u₀ : u 0=I (1,0) := rfl
  have u₁ : u 1=I (0,1) := rfl
  unfold R normGrad normTransverseAct normPlaneAct normTransverseActualDirectional
  simp only [p,q,ContinuousLinearMap.comp_apply,Fin.sum_univ_two,Prod.fst_sub,Prod.snd_sub,u₀,u₁,and_self]

theorem norm_actual_native_D_vertical_and_G_full_same_pull
    (P:U→SpaceTimeModel) (W:SectionCovector SpaceTimeModel) (f:U→ℝ) (x:U)
    (P₂:ContDiffAt ℝ 2 P x)
    (W₁:DifferentiableAt ℝ W (P x)) (f₂:ContDiffAt ℝ 2 f x) :
    let D := fun y=>sectionPullOne P W y w
    let G := fun y=>d y w f
    DifferentiableAt ℝ D x ∧ DifferentiableAt ℝ G x := by
  intro D G
  have p : DifferentiableAt ℝ (sectionPullOne P W) x :=
    (W₁.comp x (P₂.differentiableAt (by decide))).clm_comp
      ((P₂.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x p,?_⟩
  exact (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x
    ((f₂.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))

end
end EMClassification
#print axioms EMClassification.norm_actual_collar_D_G_mixed_is_intrinsic_planar
#print axioms EMClassification.norm_actual_native_D_vertical_and_G_full_same_pull
