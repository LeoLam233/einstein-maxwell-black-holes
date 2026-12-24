import TOD4_HORIZONTAL_CONTACT_ACTUAL_ROUGH_TEST_R4
import TOD4_HORIZONTAL_ACTUAL_CONTACT_ZERO_FIELDS_R3

/-! Same unit, density and current in the log estimate. The
continuous drift from the q² contact price is written as an
actual first-order operator, with one lower bound for its
principal coefficient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def contactCoordinateRaised (H : SpaceModel→Ix3→Ix3→ℝ)
    (q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  ∑ j : Ix3,H x i j*fderiv ℝ q x (horizontalSpatialAxis j)

def contactCoordinatePrincipal (H : SpaceModel→Ix3→Ix3→ℝ)
    (ρ N q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  (ρ x/(2*N x))*contactCoordinateRaised H q x i

def contactCoordinateFlux (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ)
    (Z : SpaceModel→Ix3→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  (ρ x/(2*N x))*(contactCoordinateRaised H q x i+2*q x*Z x i)

def contactCoordinateFluxDrift (ρ N : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (i : Ix3) : ℝ := (ρ x/N x)*Z x i

def contactCoordinateSourceDrift (H : SpaceModel→Ix3→Ix3→ℝ)
    (ρ q : SpaceModel→ℝ) (C : ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  ρ x*C*contactCoordinateRaised H q x i

theorem contactCoordinateFlux_same_decomposition
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (i : Ix3) :
    contactCoordinateFlux H ρ N q Z x i=contactCoordinatePrincipal H ρ N q x i+
      contactCoordinateFluxDrift ρ N Z x i*q x := by
  unfold contactCoordinateFlux contactCoordinatePrincipal contactCoordinateFluxDrift
  by_cases hN : N x=0
  · simp [hN]
  · field_simp

theorem contactCoordinatePrincipal_uniform (H : Ix3→Ix3→ℝ)
    (ρ N ρ₀ N₁ ell : ℝ) (hρ : ρ₀≤ρ) (hρ₀ : 0<ρ₀) (hN : 0<N) (hNN : N≤N₁) (hell : 0<ell)
    (hH : ∀ u : V3,ell*(∑ i : Ix3,(u i)^2)≤∑ i : Ix3,∑ j : Ix3,u i*H i j*u j)
    (u : V3) :
    (ρ₀*ell/(2*N₁))*(∑ i : Ix3,(u i)^2)≤
      ∑ i : Ix3,∑ j : Ix3,u i*((ρ/(2*N))*H i j)*u j := by
  have hρpos := hρ₀.trans_le hρ
  have hS : 0≤(∑ i : Ix3,(u i)^2) := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hp : ρ₀/(2*N₁)≤ρ/(2*N) :=
    div_le_div₀ hρpos.le hρ (by positivity) (mul_le_mul_of_nonneg_left hNN (by norm_num))
  have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hell.le hS)
  have hp₀ : 0≤ρ/(2*N) := div_nonneg hρpos.le (mul_nonneg (by norm_num) hN.le)
  have j := mul_le_mul_of_nonneg_left (hH u) hp₀
  calc
    _ = (ρ₀/(2*N₁))*(ell*∑ i : Ix3,(u i)^2) := by ring
    _ ≤ (ρ/(2*N))*(∑ i : Ix3,∑ j : Ix3,u i*H i j*u j) := h.trans j
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem actualHorizontal_contact_log_same_density
    (H : SpaceModel→Ix3→Ix3→ℝ) (ρ N q : SpaceModel→ℝ) (Z F : SpaceModel→Ix3→ℝ)
    (L : SpaceModel→ℝ) (C₀ : ℝ) (U Q : Set SpaceModel) (hQ : IsCompact Q) (hQU : Q⊆U)
    (C : Ix3→NNReal) (hF : ∀ i,LipschitzWith (C i) (fun y=>F y i))
    (hFC : ∀ i,HasCompactSupport (fun y=>F y i)) (hFR : ∀ i,ContDiff ℝ 1 (fun y=>F y i))
    (hL : Continuous L)
    (hCurrent : ∀ y∈Q,F y=contactCoordinateFlux H ρ N q Z y)
    (hSource : ∀ y∈Q,L y=∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ y i*
      fderiv ℝ q y (horizontalSpatialAxis i))
    (hRight : ∀ y∈U,(∑ i : Ix3,fderiv ℝ (fun z=>F z i) y (horizontalSpatialAxis i))≤L y)
    (Ψ : SpaceModel→ℝ) (Cq CΨ MΨ : NNReal)
    (hq : LipschitzWith Cq q) (hΨ : LipschitzWith CΨ Ψ) (hq0 : ∀ y,0≤q y) (hΨ0 : ∀ y,0≤Ψ y)
    (hΨB : ∀ y,|Ψ y|≤MΨ) (hΨS : tsupport Ψ⊆Q) (τ : NNReal) (hτ : 0<τ) :
    let W := fun y i => -(contactCoordinatePrincipal H ρ N q y i+
      contactCoordinateFluxDrift ρ N Z y i*q y)/(q y+τ)
    let Dz := fun y i => -(fderiv ℝ q y (horizontalSpatialAxis i))/(q y+τ)
    0 ≤ ∫ y, -(∑ i : Ix3,W y i*fderiv ℝ Ψ y (horizontalSpatialAxis i)) -
      Ψ y*(∑ i : Ix3,(W y i+contactCoordinateSourceDrift H ρ q C₀ y i)*Dz y i) := by
  have h := horizon_log_weak_of_rough_divergence_with_source horizontalSpatialAxis
    (contactCoordinatePrincipal H ρ N q) (contactCoordinateFluxDrift ρ N Z)
    (contactCoordinateSourceDrift H ρ q C₀) (fun _=>0) Q q Ψ hq hΨ hq0 hΨ0 hΨB hΨS τ hτ
    (fun φ D hφ hφ0 hK=>by
      have J := actualHorizontal_contact_rough_weak_divergence F L φ horizontalSpatialAxis
        U Q hQ hQU C D hF hFC hFR hL hφ hK hφ0 hRight
      have E : (fun y=>(∑ i : Ix3,F y i*fderiv ℝ φ y (horizontalSpatialAxis i))+L y*φ y) =
          (fun y=>(∑ i : Ix3,(contactCoordinatePrincipal H ρ N q y i+
            contactCoordinateFluxDrift ρ N Z y i*q y)*fderiv ℝ φ y (horizontalSpatialAxis i))+
            ((∑ i : Ix3,contactCoordinateSourceDrift H ρ q C₀ y i*fderiv ℝ q y (horizontalSpatialAxis i))+
              (0:ℝ)*q y)*φ y) := by
        funext y
        by_cases hy : y∈Q
        · rw [hCurrent y hy,hSource y hy]
          simp only [contactCoordinateFlux_same_decomposition,zero_mul,add_zero]
        · have hOff : y∉tsupport φ := fun h=>hy (hK h)
          have hφz : φ y=0 := image_eq_zero_of_notMem_tsupport hOff
          have hDz : fderiv ℝ φ y=0 := fderiv_of_notMem_tsupport ℝ hOff
          simp only [hφz,hDz,zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
      rwa [←E])
  simpa only [zero_mul,zero_div,sub_zero] using h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contactCoordinateFlux_same_decomposition
#print axioms EMClassification.Tod4.contactCoordinatePrincipal_uniform
#print axioms EMClassification.Tod4.actualHorizontal_contact_log_same_density
