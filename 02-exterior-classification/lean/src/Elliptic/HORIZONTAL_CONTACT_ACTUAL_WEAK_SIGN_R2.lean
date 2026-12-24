import TOD4_HORIZONTAL_CONTACT_ACTUAL_FIRST_NEAR_R2
import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4
import Mathlib.Analysis.Calculus.Rademacher

/-! Convert the same physical horizontal contact inequality into
its true weak supersolution sign. The flux is unchanged; the
quadratic right-hand side is read as a bounded first order term
on the same q and the same density. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualHorizontal_contact_IBP_one
    (F φ : SpaceModel→ℝ) (v : SpaceModel) (C D : NNReal)
    (hF : LipschitzWith C F) (hφ : LipschitzWith D φ) (hK : HasCompactSupport φ)
    (hF₁ : ∀ x,DifferentiableAt ℝ F x) (hφ₁ : ∀ x,DifferentiableAt ℝ φ x) :
    (∫ x,fderiv ℝ F x v*φ x)= -(∫ x,F x*fderiv ℝ φ x v) := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ:=(volume : Measure SpaceModel)) hF hφ hK v
  simp_rw [(hF₁ _).lineDeriv_eq_fderiv,(hφ₁ _).lineDeriv_eq_fderiv,map_neg,neg_mul,integral_neg] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>mul_comm _ _)

theorem actualHorizontal_contact_weak_integrated
    (φ q L : SpaceModel→ℝ) (F : SpaceModel→Ix3→ℝ)
    (v : Ix3→SpaceModel) (C : Ix3→NNReal) (D : NNReal)
    (hF : ∀ i,LipschitzWith (C i) (fun x=>F x i)) (hφ : LipschitzWith D φ)
    (hK : HasCompactSupport φ) (hF₁ : ∀ i x,DifferentiableAt ℝ (fun y=>F y i) x)
    (hφ₁ : ∀ x,DifferentiableAt ℝ φ x)
    (hSign : ∀ x,0≤φ x)
    (hRight : ∀ x,φ x≠0 → (∑ i : Ix3,fderiv ℝ (fun y=>F y i) x (v i))≤L x)
    (hIn₀ : ∀ i,Integrable (fun x=>fderiv ℝ (fun y=>F y i) x (v i)*φ x))
    (hIn₁ : ∀ i,Integrable (fun x=>F x i*fderiv ℝ φ x (v i)))
    (hIn₂ : Integrable (fun x=>L x*φ x)) (C₀ : ℝ)
    (raisedDQ : SpaceModel→V3) (ρ : SpaceModel→ℝ)
    (hL : ∀ x,L x=∑ i : Ix3,(ρ x*C₀*raisedDQ x i)*fderiv ℝ q x (v i)) :
    0≤(∫ x,∑ i : Ix3,F x i*fderiv ℝ φ x (v i))+
        ∫ x,(∑ i : Ix3,(ρ x*C₀*raisedDQ x i)*fderiv ℝ q x (v i))*φ x := by
  have hIntD : Integrable (fun x=>(∑ i : Ix3,fderiv ℝ (fun y=>F y i) x (v i))*φ x) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _=>hIn₀ i)
  have hI : (∫ x,(∑ i : Ix3,fderiv ℝ (fun y=>F y i) x (v i))*φ x)≤
      ∫ x,L x*φ x := integral_mono hIntD hIn₂ (fun x=>by
    by_cases h : φ x=0
    · simp only [h,mul_zero,le_refl]
    · exact mul_le_mul_of_nonneg_right (hRight x h) (hSign x))
  have hIBP : (∫ x,(∑ i : Ix3,fderiv ℝ (fun y=>F y i) x (v i))*φ x) =
      -(∫ x,∑ i : Ix3,F x i*fderiv ℝ φ x (v i)) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _=>hIn₀ i),integral_finsetSum _ (fun i _=>hIn₁ i),←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact actualHorizontal_contact_IBP_one (fun x=>F x i) φ (v i) (C i) D (hF i) hφ hK (hF₁ i) hφ₁
  rw [hIBP] at hI
  simp_rw [hL] at hI
  linarith only [hI]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_contact_IBP_one
#print axioms EMClassification.Tod4.actualHorizontal_contact_weak_integrated