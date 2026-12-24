import TOD4_HORIZONTAL_CONTACT_ACTUAL_ROUGH_LOG_R7
import TOD6_HORIZON_ACTUAL_LOG_WEAK_TEST_ON_BALL

/-! Physical contact divergence in exactly the written real
derivatives accepted by the source-bearing Moser estimates.
The compact representatives are used only to admit same-chart
tests and disappear on their actual support. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def actualContactPrincipalMatrix (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N : SpaceModel→ℝ)
    (x : SpaceModel) (i j : Ix3) : ℝ := (ρ x/(2*N x))*H x i j

theorem actualContact_axis_same_written_basis (i : Ix3) :
    horizontalSpatialAxis i=horizonWrittenBasis i := by
  rw [horizonWrittenBasis,EuclideanSpace.basisFun_apply]
  let f : Ix3→ℝ := Pi.single i (1:ℝ)
  change WithLp.toLp 2 (fun j : Ix3=>if j=i then (1:ℝ) else 0)=WithLp.toLp 2 f
  have H : (fun j : Ix3=>if j=i then (1:ℝ) else 0)=f := by
    funext j
    by_cases h : j=i <;> simp [f,h]
  rw [H]

theorem actualContact_principal_same_written (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) :
    contactCoordinatePrincipal H ρ N q x i=
      ∑ j : Ix3,actualContactPrincipalMatrix H ρ N x i j *
        fderiv ℝ q x (horizonWrittenBasis j) := by
  unfold contactCoordinatePrincipal contactCoordinateRaised
  simp only [Finset.mul_sum,actualContact_axis_same_written_basis,actualContactPrincipalMatrix,mul_assoc]

theorem actualHorizontal_contact_same_general_weak_test
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z F : SpaceModel→Ix3→ℝ)
    (L : SpaceModel→ℝ) (C₀ : ℝ) (U Q : Set SpaceModel) (hQ : IsCompact Q) (hQU : Q⊆U)
    (C : Ix3→NNReal) (hF : ∀ i,LipschitzWith (C i) (fun y=>F y i))
    (hFC : ∀ i,HasCompactSupport (fun y=>F y i)) (hFR : ∀ i,ContDiff ℝ 1 (fun y=>F y i))
    (hL : Continuous L)
    (hCurrent : ∀ y∈Q,F y=contactCoordinateFlux H ρ N q Z y)
    (hSource : ∀ y∈Q,L y=∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ y i*
      fderiv ℝ q y (horizontalSpatialAxis i))
    (hRight : ∀ y∈U,(∑ i : Ix3,fderiv ℝ (fun z=>F z i) y (horizontalSpatialAxis i))≤L y) :
    ∀ (φ : SpaceModel→ℝ) (D : NNReal),LipschitzWith D φ → (∀ x,0≤φ x)→tsupport φ⊆Q →
      0≤∫ x,
        (∑ i : Ix3,((∑ j : Ix3,actualContactPrincipalMatrix H ρ N x i j*
          fderiv ℝ q x (horizonWrittenBasis j))+contactCoordinateFluxDrift ρ N Z x i*q x)*
          fderiv ℝ φ x (horizonWrittenBasis i))+
        (∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ x i*
          fderiv ℝ q x (horizonWrittenBasis i))*φ x := by
  intro φ D hφ hφ0 hK
  have J := actualHorizontal_contact_rough_weak_divergence F L φ horizontalSpatialAxis
    U Q hQ hQU C D hF hFC hFR hL hφ hK hφ0 hRight
  let S := fun x=>∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ x i*
    fderiv ℝ q x (horizonWrittenBasis i)
  have E (x : SpaceModel) : (∑ i : Ix3,F x i*fderiv ℝ φ x (horizontalSpatialAxis i))+L x*φ x =
      (∑ i : Ix3,((∑ j : Ix3,actualContactPrincipalMatrix H ρ N x i j*
          fderiv ℝ q x (horizonWrittenBasis j))+contactCoordinateFluxDrift ρ N Z x i*q x)*
          fderiv ℝ φ x (horizonWrittenBasis i))+S x*φ x := by
    by_cases hx : x∈Q
    · rw [hCurrent x hx,hSource x hx]
      simp only [contactCoordinateFlux_same_decomposition,actualContact_principal_same_written,
        actualContact_axis_same_written_basis,S]
    · have hOff : x∉tsupport φ := fun h=>hx (hK h)
      have hφz : φ x=0 := image_eq_zero_of_notMem_tsupport hOff
      have hDz : fderiv ℝ φ x=0 := fderiv_of_notMem_tsupport ℝ hOff
      simp only [hφz,hDz,zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  simp_rw [E] at J
  exact J

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualContact_principal_same_written
#print axioms EMClassification.Tod4.actualHorizontal_contact_same_general_weak_test