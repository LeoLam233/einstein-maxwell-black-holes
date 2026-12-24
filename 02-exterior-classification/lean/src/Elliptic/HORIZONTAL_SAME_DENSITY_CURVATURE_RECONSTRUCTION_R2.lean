import TOD4_HORIZONTAL_HODGE_DENSITY_FRAME_R4
import TOD4_HORIZONTAL_CONTACT_DIVERGENCE_R3

/-! The original horizontal curvature equation can be consumed
directly in the true density basis. The four real fields, Ω,
and the compound transformed source use one h-volume and one
orientation; no auxiliary 3D orthonormal choice enters this step. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped Matrix BigOperators
noncomputable section

theorem horizontalCurvatureMatrix_combination
    (ρ m p j : ℝ) (hρ : ρ≠0)
    (c E₁ B₁ B : V3) (Ω F F₁ G₁ : M3)
    (hF : ∀ i k,F i k= -ρ*horizontalCurvatureMatrix B i k)
    (hF₁ : ∀ i k,F₁ i k= -ρ*horizontalCurvatureMatrix B₁ i k)
    (hG₁ : ∀ i k,G₁ i k= ρ*horizontalCurvatureMatrix E₁ i k)
    (hΩ : ∀ i k,Ω i k=ρ*horizontalCurvatureMatrix c i k)
    (hS : ∀ i k,F i k+p*F₁ i k+j*G₁ i k= -m*Ω i k) :
    B+qRaw p j E₁ B₁=m • c := by
  funext k
  apply (mul_left_cancel₀ hρ)
  fin_cases k
  · have h := hS 1 2
    rw [hF,hF₁,hG₁,hΩ] at h
    change -ρ*B 0+p*(-ρ*B₁ 0)+j*(ρ*E₁ 0)= -m*(ρ*c 0) at h
    change ρ*(B 0+(p*B₁ 0-j*E₁ 0))=ρ*(m*c 0)
    linear_combination -h
  · have h := hS 2 0
    rw [hF,hF₁,hG₁,hΩ] at h
    change -ρ*B 1+p*(-ρ*B₁ 1)+j*(ρ*E₁ 1)= -m*(ρ*c 1) at h
    change ρ*(B 1+(p*B₁ 1-j*E₁ 1))=ρ*(m*c 1)
    linear_combination -h
  · have h := hS 0 1
    rw [hF,hF₁,hG₁,hΩ] at h
    change -ρ*B 2+p*(-ρ*B₁ 2)+j*(ρ*E₁ 2)= -m*(ρ*c 2) at h
    change ρ*(B 2+(p*B₁ 2-j*E₁ 2))=ρ*(m*c 2)
    linear_combination -h

theorem actualHorizontal_density_curvature_reconstruction
    (ρ m p j : ℝ) (hρ : ρ≠0) (E₁ B₁ B : V3)
    (Ω F F₁ G₁ : M3) (hSk : ∀ i k,Ω i k= -Ω k i)
    (hF : ∀ i k,F i k= -ρ*horizontalCurvatureMatrix B i k)
    (hF₁ : ∀ i k,F₁ i k= -ρ*horizontalCurvatureMatrix B₁ i k)
    (hG₁ : ∀ i k,G₁ i k= ρ*horizontalCurvatureMatrix E₁ i k)
    (hS : ∀ i k,F i k+p*F₁ i k+j*G₁ i k= -m*Ω i k) :
    B+qRaw p j E₁ B₁=m • horizontalCurvatureDensityRead ρ Ω := by
  have hΩ := horizontalCurvature_density_read_inverse ρ hρ Ω hSk
  apply horizontalCurvatureMatrix_combination ρ m p j hρ _ E₁ B₁ B Ω F F₁ G₁ hF hF₁ hG₁ _ hS
  intro i k
  exact (congrFun (congrFun hΩ i) k).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalCurvatureMatrix_combination
#print axioms EMClassification.Tod4.actualHorizontal_density_curvature_reconstruction