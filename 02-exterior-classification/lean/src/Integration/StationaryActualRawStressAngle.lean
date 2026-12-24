import integration_tod3.StationaryActualAngleReferenceStress
import integration_tod3.StationaryActualSignedSource
import integration_tod3.StationaryStressConformal

/-! Recover the raw stress derivative in the same physical
rank-deformed metric. The reference calculation is a genuine
source for Dg, and covariance transports both the differentiated
source and the two rank-one frame derivatives. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped BigOperators Topology
open Tod4
noncomputable section

def actualTwoFieldSource (G : R4) (P Q : Two) : R4 :=
  sourcePairMatrix G P P+sourcePairMatrix G Q Q

theorem actualTwoFieldSource_reads (G : R4) (P Q : Two) (i j : Ix) :
    actualTwoFieldSource G P Q i j=sourcePair G P P i j+sourcePair G Q Q i j := by
  simp only [actualTwoFieldSource,Matrix.add_apply,actual_sourcePairMatrix_read]

theorem actualInverseConformal_angle
    (g : R4) (D : ℝ→ℝ) (dD θ : ℝ)
    (hg : IsUnit g.det) (hD0 : D θ≠0) (hD : HasDerivAt D dD θ) (i j : Ix) :
    HasDerivAt (fun t=>(((D t) • g)⁻¹ : R4) i j)
      (-(dD/D θ)*((((D θ) • g)⁻¹ : R4) i j)) θ := by
  have nz : ∀ᶠ t in 𝓝 θ,D t≠0 :=
    hD.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hD0)
  have eq : (fun t=>(((D t) • g)⁻¹ : R4) i j)=ᶠ[𝓝 θ] (fun t=>(D t)⁻¹*(g⁻¹ : R4) i j) :=
    nz.mono (fun t ht=>by
      have h := congrArg (fun M : R4=>M i j) (actual_conformal_inverse g (D t) ht hg)
      simpa only [Matrix.smul_apply,smul_eq_mul] using h)
  have H := (hD.inv hD0).mul_const ((g⁻¹ : R4) i j)
  have hRead := congrArg (fun M : R4=>M i j) (actual_conformal_inverse g (D θ) hD0 hg)
  simp only [Matrix.smul_apply,smul_eq_mul] at hRead
  change HasDerivAt _ ((-dD/(D θ)^2)*((g⁻¹ : R4) i j)) θ at H
  have e : (-dD/(D θ)^2)*((g⁻¹ : R4) i j)=
      -(dD/D θ)*((((D θ) • g)⁻¹ : R4) i j) := by
    rw [hRead]
    field_simp
  rw [e] at H
  exact H.congr_of_eventuallyEq eq

theorem actual_raw_two_field_source_derivative
    (A g₀ g₁ : ℝ→R4) (P Q : ℝ→Two) (K : Two) (θ : ℝ) (M : R4)
    (hA : MatrixAngleDeriv A (A θ*M) θ)
    (geom : ∀ᶠ t in 𝓝 θ,IsUnit (g₀ t).det ∧ IsUnit (g₁ t).det ∧
      IsUnit (A t).det ∧ g₁ t=(A t).transpose*g₀ t*A t)
    (hRef : MatrixAngleDeriv (fun t=>actualTwoFieldSource (g₀ t)⁻¹ (P t) (Q t))
      (-(sourcePairMatrix (g₀ θ)⁻¹ K (Q θ))) θ) :
    let P₁ : ℝ→Two := fun t=>pullActualTwo (fun a i=>(A t a i:ℂ)) (P t)
    let Q₁ : ℝ→Two := fun t=>pullActualTwo (fun a i=>(A t a i:ℂ)) (Q t)
    let K₁ : Two := pullActualTwo (fun a i=>(A θ a i:ℂ)) K
    let S : ℝ→R4 := fun t=>actualTwoFieldSource (g₁ t)⁻¹ (P₁ t) (Q₁ t)
    MatrixAngleDeriv S (M.transpose*S θ+S θ*M-sourcePairMatrix (g₁ θ)⁻¹ K₁ (Q₁ θ)) θ := by
  let C : ℝ→R4 := fun t=>actualTwoFieldSource (g₀ t)⁻¹ (P t) (Q t)
  let Cdot := -(sourcePairMatrix (g₀ θ)⁻¹ K (Q θ))
  let N := A θ*M
  let P₁ : ℝ→Two := fun t=>pullActualTwo (fun a i=>(A t a i:ℂ)) (P t)
  let Q₁ : ℝ→Two := fun t=>pullActualTwo (fun a i=>(A t a i:ℂ)) (Q t)
  let K₁ : Two := pullActualTwo (fun a i=>(A θ a i:ℂ)) K
  let S : ℝ→R4 := fun t=>actualTwoFieldSource (g₁ t)⁻¹ (P₁ t) (Q₁ t)
  have eq : ∀ᶠ t in 𝓝 θ,S t=(A t).transpose*C t*A t := by
    filter_upwards [geom] with t hg
    obtain ⟨h₀,h₁,hJ,hMet⟩ := hg
    have hi := actualInverseMetric_congruence (g₀ t) (g₁ t) (A t) h₀ h₁ hJ hMet
    have hp := actual_Hermitian_covariance (g₀ t)⁻¹ (g₁ t)⁻¹ (A t) (P t) (P t) hi
    have hq := actual_Hermitian_covariance (g₀ t)⁻¹ (g₁ t)⁻¹ (A t) (Q t) (Q t) hi
    change sourcePairMatrix (g₁ t)⁻¹ (P₁ t) (P₁ t)+sourcePairMatrix (g₁ t)⁻¹ (Q₁ t) (Q₁ t)=
      (A t).transpose*(sourcePairMatrix (g₀ t)⁻¹ (P t) (P t)+sourcePairMatrix (g₀ t)⁻¹ (Q t) (Q t))*A t
    change sourcePairMatrix (g₁ t)⁻¹ (P₁ t) (P₁ t)=_ at hp
    change sourcePairMatrix (g₁ t)⁻¹ (Q₁ t) (Q₁ t)=_ at hq
    rw [hp,hq,mul_add,add_mul]
  obtain ⟨h₀,h₁,hJ,hMet⟩ := geom.self_of_nhds
  have hi := actualInverseMetric_congruence (g₀ θ) (g₁ θ) (A θ) h₀ h₁ hJ hMet
  have hCa : sourcePairMatrix (g₁ θ)⁻¹ K₁ (Q₁ θ)=
      (A θ).transpose*sourcePairMatrix (g₀ θ)⁻¹ K (Q θ)*A θ :=
    actual_Hermitian_covariance (g₀ θ)⁻¹ (g₁ θ)⁻¹ (A θ) K (Q θ) hi
  have hLeft := actual_matrix_angle_mul (fun t=>(A t).transpose) C N.transpose Cdot θ
    (actual_matrix_angle_transpose A N θ hA) hRef
  have hWhole := actual_matrix_angle_mul (fun t=>(A t).transpose*C t) A
      (N.transpose*C θ+(A θ).transpose*Cdot) N θ hLeft hA
  have hRead :
      (N.transpose*C θ+(A θ).transpose*Cdot)*A θ+(A θ).transpose*C θ*N=
        M.transpose*S θ+S θ*M-sourcePairMatrix (g₁ θ)⁻¹ K₁ (Q₁ θ) := by
    rw [eq.self_of_nhds,hCa]
    unfold N Cdot
    rw [Matrix.transpose_mul]
    noncomm_ring
  rw [hRead] at hWhole
  change MatrixAngleDeriv S (M.transpose*S θ+S θ*M-sourcePairMatrix (g₁ θ)⁻¹ K₁ (Q₁ θ)) θ
  intro i j
  exact (hWhole i j).congr_of_eventuallyEq
    (eq.mono (fun _ h=>congrArg (fun R : R4=>R i j) h))

#print axioms actualInverseConformal_angle
#print axioms actual_raw_two_field_source_derivative
end
end EMClassification.Tod3.StationaryTransform

