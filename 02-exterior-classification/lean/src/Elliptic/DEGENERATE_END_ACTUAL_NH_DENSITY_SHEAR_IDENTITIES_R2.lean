import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_MAXWELL_WEDGE

/-! Pointwise screen identities in an actual orthonormal
frame of the same near-horizon metric. The W covector is
dΓ+Γh, and its full symmetric covariant derivative is used. -/
namespace EMClassification.Tod4
open Matrix
open scoped BigOperators
noncomputable section

theorem actualNH_same_density_screen_symmetric_derivative
    (Γ K P : ℝ) (p h W : Fin 2→ℝ)
    (H Rh S : Matrix (Fin 2) (Fin 2) ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (Γ₀ : 0<Γ)
    (Wread : ∀ i,W i=p i+Γ*h i)
    (originalEinstein : ∀ i j,K*γ i j=h i*h j/2-Rh i j+P*γ i j)
    (symProduct : ∀ i j,S i j=H i j+(p i*h j+h i*p j)/2+Γ*Rh i j) :
    ∀ i j,S i j=H i j+(W i*W j-p i*p j)/(2*Γ)+(P-K)*Γ*γ i j := by
  intro i j
  have R : Rh i j=h i*h j/2+(P-K)*γ i j := by
    linarith only [originalEinstein i j]
  rw [symProduct,R,Wread,Wread]
  field_simp [Γ₀.ne']; ring

theorem actualNH_same_density_screen_horizontal_curvature
    (Γ K P : ℝ) (p W : Fin 2→ℝ)
    (H S : Matrix (Fin 2) (Fin 2) ℝ)
    (Γ₀ : 0<Γ)
    (shear : ∀ i j,S i j=H i j+(W i*W j-p i*p j)/(2*Γ)+(P-K)*Γ*(1:Matrix (Fin 2) (Fin 2) ℝ) i j)
    (solenoidal : ∑ i : Fin 2,S i i=0) :
    K=(∑ i : Fin 2,H i i)/(2*Γ)+((∑ i : Fin 2,(W i)^2)-(∑ i : Fin 2,(p i)^2))/(4*Γ^2)+P := by
  have E := solenoidal
  rw [Fin.sum_univ_two,shear 0 0,shear 1 1] at E
  have Q₁ : (1:Matrix (Fin 2) (Fin 2) ℝ) 0 0=1 := by simp
  have Q₂ : (1:Matrix (Fin 2) (Fin 2) ℝ) 1 1=1 := by simp
  rw [Q₁,Q₂] at E
  simp only [Fin.sum_univ_two]
  apply sub_eq_zero.mp
  have T := congrArg (fun q : ℝ=> -q/(2*Γ)) E
  convert T using 1 <;> field_simp [Γ₀.ne'] <;> ring

theorem actualNH_same_density_shear_divergence_cancellation
    (Γ K P a pSq dΓ dΔ da dpSq W WG SW DW Δ divS dSource : ℝ)
    (g : 0<Γ)
    (hessianDiv : divS=dΔ+K*dΓ+
      (DW-Δ*dΓ-dpSq/2)/(2*Γ)-(WG*W-pSq*dΓ)/(2*Γ^2)+dSource)
    (flowDeriv : DW=2*SW-da/2)
    (sourceDeriv : dSource= -dΔ/2+(dpSq-da)/(4*Γ)-(pSq-a)*dΓ/(4*Γ^2))
    (curvature : K=Δ/(2*Γ)+(a-pSq)/(4*Γ^2)+P) :
    (dΔ-da/Γ+a*dΓ/Γ^2)/2 =
      divS-SW/Γ-P*dΓ+WG*W/(2*Γ^2) := by
  rw [hessianDiv,flowDeriv,sourceDeriv,curvature]
  field_simp [g.ne']; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_density_screen_symmetric_derivative
#print axioms EMClassification.Tod4.actualNH_same_density_screen_horizontal_curvature
#print axioms EMClassification.Tod4.actualNH_same_density_shear_divergence_cancellation
