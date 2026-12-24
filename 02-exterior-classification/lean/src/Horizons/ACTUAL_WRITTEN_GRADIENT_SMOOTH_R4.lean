import NULL_AREA_GRADIENT_CONTDIFF_R2
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_written_gradient_smooth_on_regular_domain
    (G : Cov2) {O : Set SpaceTimeModel} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hDet : ∀ x ∈ O, (G x).det ≠ 0) (f : SpaceTimeModel → ℝ)
    (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (chartGradient G f) O := by
  have hInv := actualMatrix_inverse_coefficient_contDiffOn O G hG hDet
  have hP (i : Ix4) : ContDiffOn ℝ ∞ (fun y => chartPartial f y i) O :=
    (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hProd (i j : Ix4) : ContDiffOn ℝ ∞
      (fun y => ((G y)⁻¹) i j * chartPartial f y j) O :=
    (hInv i j).mul (hP j)
  have hRead (i : Ix4) : ContDiffOn ℝ ∞ (fun y => chartGradient G f y i) O := by
    have hS := (((hProd i 0).add (hProd i 1)).add (hProd i 2)).add (hProd i 3)
    apply hS.congr
    intro x hx
    change (∑ j : Ix4, ((G x)⁻¹) i j * chartPartial f x j) = _
    simp only [Fin.sum_univ_four]
  rw [← show (fun y : SpaceTimeModel => ∑ i : Ix4, chartGradient G f y i • eAxis i) =
      chartGradient G f from funext (fun y => sum_smul_eAxis (chartGradient G f y))]
  have h0 := (hRead 0).smul (contDiffOn_const (c:=eAxis 0))
  have h1 := (hRead 1).smul (contDiffOn_const (c:=eAxis 1))
  have h2 := (hRead 2).smul (contDiffOn_const (c:=eAxis 2))
  have h3 := (hRead 3).smul (contDiffOn_const (c:=eAxis 3))
  apply (((h0.add h1).add h2).add h3).congr
  intro x _
  simp only [Fin.sum_univ_four]; rfl

end
end EMClassification
#print axioms EMClassification.horizon_written_gradient_smooth_on_regular_domain
