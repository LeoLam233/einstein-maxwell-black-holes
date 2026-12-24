import C30RTod5TheTruePositiveAngularChartChangesTransportTheSamePhysicalAreaContractionWithoutASecondFormR2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.Recovery
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => modelWithCornersSelf ℝ A₂

/-- Identifying both angular writers with one original tangent metric
pays the actual matrix overlap, including the off-diagonal coefficient.
The same derivative is the one to which the radial-quotient orientation
applies. No independent metric, velocity, or reoriented chart is chosen. -/
theorem c30rTod5_the_one_original_angular_metric_and_its_true_physical_two_columns_pay_the_actual_Gram_transition
    {C : Type*} [TopologicalSpace C] [ChartedSpace A₂ C] [IsManifold IA ∞ C]
    (e : C→OpenPartialHomeomorph C A₂)
    (ec : ∀ i,ContMDiffOn IA IA ∞ (e i) (e i).source)
    (ic : ∀ i,ContMDiffOn IA IA ∞ (e i).symm (e i).target)
    (γ : C→A₂→L[ℝ]A₂→L[ℝ]ℝ)
    (R : ∀ i, KNActualHorizonAngularKillingRoom (e i).target)
    (read : ∀ i z,z∈(e i).target→∀ k l,
      let D := mfderiv IA IA (e i).symm z
      c30rTod5NativeAngularGram (R i) z k l=
        γ ((e i).symm z) (D (knActualAngularAxis k)) (D (knActualAngularAxis l))) :
    ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
      let J := fderiv ℝ (e j ∘ (e i).symm) z
      HasFDerivAt (e j ∘ (e i).symm) J z ∧
      c30rTod5NativeAngularGram (R i) z=(c30rTod5NativeAngularJacobian J).transpose*
        c30rTod5NativeAngularGram (R j) (e j ((e i).symm z))*c30rTod5NativeAngularJacobian J := by
  intro i j z Z Y J
  let E := e i
  let F := e j
  let T := F∘E.symm
  let x := E.symm z
  let y := F x
  have yT : y∈F.target := F.map_source Y
  have old : F.symm y=x := F.left_inv Y
  have mE : ContMDiffAt IA IA ∞ E.symm z := (ic i).contMDiffAt (E.open_target.mem_nhds Z)
  have mF : ContMDiffAt IA IA ∞ F x := (ec j).contMDiffAt (F.open_source.mem_nhds Y)
  have Tm : ContMDiffAt IA IA ∞ T z := mF.comp z mE
  have dJ : HasFDerivAt T J z :=
    ((contMDiffAt_iff_contDiffAt.mp Tm).differentiableAt (by simp)).hasFDerivAt
  have jM : HasMFDerivAt IA IA T z J := hasMFDerivAt_iff_hasFDerivAt.mpr dJ
  refine ⟨dJ,?_⟩
  let U : A₂→L[ℝ]A₂ := mfderiv IA IA E.symm z
  let V : A₂→L[ℝ]A₂ := mfderiv IA IA F.symm y
  have fM : HasMFDerivAt IA IA F.symm y V :=
    (((ic j).contMDiffAt (F.open_target.mem_nhds yT)).mdifferentiableAt (by simp)).hasMFDerivAt
  have tr : E.symm=ᶠ[𝓝 z] F.symm∘T := by
    filter_upwards [mE.continuousAt.eventually (F.open_source.mem_nhds Y)] with w W
    exact (F.left_inv W).symm
  have h : U=V.comp J := ((fM.comp z jM).congr_of_eventuallyEq tr).mfderiv
  let a := knActualAngularAxis
  have readA (w : A₂) : w=w 0•a 0+w 1•a 1 := by
    ext k
    fin_cases k <;> simp [a,knActualAngularAxis,EuclideanSpace.single_apply]
  have panel (k l : Fin 2) :
    γ x (V (J (a k))) (V (J (a l)))=
      (∑ q : Fin 2,(∑ p : Fin 2,(J (a k)) p*γ x (V (a p)) (V (a q)))*(J (a l)) q) := by
    conv_lhs =>
      rw [readA (J (a k)),readA (J (a l))]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Fin.sum_univ_two]
    ring
  ext k l
  change c30rTod5NativeAngularGram (R i) z k l =
    ((c30rTod5NativeAngularJacobian J).transpose*c30rTod5NativeAngularGram (R j) y*
      c30rTod5NativeAngularJacobian J) k l
  have r (p q : Fin 2) : c30rTod5NativeAngularGram (R j) y p q=γ x (V (a p)) (V (a q)) := by
    rw [read j y yT p q]
    change γ (F.symm y) (V (a p)) (V (a q))=γ x (V (a p)) (V (a q))
    rw [old]
  rw [read i z Z k l]
  change γ x (U (a k)) (U (a l))=_
  rw [h]
  simp only [ContinuousLinearMap.comp_apply,Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [r]
  exact panel k l

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_one_original_angular_metric_and_its_true_physical_two_columns_pay_the_actual_Gram_transition