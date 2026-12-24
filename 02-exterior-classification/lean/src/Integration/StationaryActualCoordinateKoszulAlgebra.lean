import integration_tod3.StationaryActualCoordinateCurvatureAlgebra

/-! Compatibility and uniqueness of the pointwise pulled
Levi-Civita connection. This is metric Koszul algebra, applied
to a nonlinear Jacobian and its actual derivative below. -/
namespace EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section

theorem actual_gaugeΓ_metric_compatibility (J R G C U : Mat) (h : J*R=1) :
    U.transpose*G*J+J.transpose*(C.transpose*G+G*C)*J+J.transpose*G*U =
      (gaugeΓ J R C U).transpose*(J.transpose*G*J)+(J.transpose*G*J)*(gaugeΓ J R C U) := by
  have read : J*gaugeΓ J R C U=C*J+U := by
    unfold gaugeΓ
    rw [mul_add]
    have e₁ : J*(R*C*J)=(J*R)*C*J := by noncomm_ring
    have e₂ : J*(R*U)=(J*R)*U := by noncomm_ring
    rw [e₁,e₂,h,one_mul,one_mul]
  have a : (gaugeΓ J R C U).transpose*(J.transpose*G*J)=
      (J*gaugeΓ J R C U).transpose*G*J := by
    rw [Matrix.transpose_mul]
    noncomm_ring
  have b : (J.transpose*G*J)*(gaugeΓ J R C U)=
      J.transpose*G*(J*gaugeΓ J R C U) := by noncomm_ring
  rw [a,b,read,Matrix.transpose_add,Matrix.transpose_mul]
  noncomm_ring

def compatibleMatricesAt (g : Cov2) (x : SpaceTimeModel) (C : Ix4→Mat) : Prop :=
  ∀ d i j,chartPartial (fun y=>g y i j) x d =
    ∑ k,(C d k i*g x k j+g x i k*C d k j)

def torsionMatricesFree (C : Ix4→Mat) : Prop := ∀ i j k,C i k j=C j k i

theorem actual_compatible_torsion_matrix_isChristoffel
    (g : Cov2) (x : SpaceTimeModel) (C : Ix4→Mat)
    (hg : IsUnit (g x).det) (s : ∀ i j,g x i j=g x j i)
    (h : compatibleMatricesAt g x C) (t : torsionMatricesFree C) (i : Ix4) :
    C i=connectionSlots g x i := by
  have formula (b j : Ix4) :
      chartPartial (fun y=>g y b j) x i+chartPartial (fun y=>g y b i) x j-
        chartPartial (fun y=>g y i j) x b=2*(g x*C i) b j := by
    rw [h i b j,h j b i,h b i j]
    simp only [Matrix.mul_apply,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [t i b k,t j b k,t j i k,s k i]
    ring
  have G : (g x)⁻¹*(g x*C i)=C i := by
    rw [←mul_assoc,Matrix.nonsing_inv_mul _ hg,one_mul]
  ext a j
  unfold connectionSlots
  change C i a j=(∑ b,((g x)⁻¹ : Mat) a b*
    (chartPartial (fun y=>g y b j) x i+chartPartial (fun y=>g y b i) x j-
      chartPartial (fun y=>g y i j) x b))/2
  simp_rw [formula]
  have e : (∑ b,((g x)⁻¹ : Mat) a b*(2*(g x*C i) b j))=
      2*(((g x)⁻¹ : Mat)*(g x*C i)) a j := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [e,G]
  ring

theorem actual_matrix_gauge_torsion (J R : Mat) (C : Ix4→Mat)
    (U : Ix4→Mat) (hC : torsionMatricesFree C)
    (hU : ∀ i j a,U i a j=U j a i) :
    torsionMatricesFree (fun i=>gaugeΓ J R (∑ a,J a i • C a) (U i)) := by
  intro i j k
  unfold gaugeΓ
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have e :
      (∑ c,(∑ b,R k b*(∑ n,J n i*C n b c))*J c j)=
        ∑ c, (∑ b,R k b*(∑ n,J n j*C n b c))*J c i := by
    calc
      _ = ∑ b,R k b*(∑ c,∑ n,J n i*C n b c*J c j) := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      _ = ∑ b,R k b*(∑ c,∑ n,J n j*C n b c*J c i) := by
        apply Finset.sum_congr rfl; intro b _
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro n _
        rw [hC c n b]
        ring
      _ = _ := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
  rw [e]
  simp only [hU i j]

#print axioms actual_gaugeΓ_metric_compatibility
#print axioms actual_compatible_torsion_matrix_isChristoffel
#print axioms actual_matrix_gauge_torsion
end
end EMClassification.Tod3.ChartCovariance

