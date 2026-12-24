import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! The same actual principal-matrix error contracts in L².
There are exactly nine chart entries; no Hilbert norm or energy
from a different metric is introduced in the comparison. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open scoped Topology BigOperators
noncomputable section

def actualNewtonMatrixSquared (P : SpaceModel→Ix3→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,(P x i j)^2

theorem actualNewton_matrix_L2_point_price
    (B P : SpaceModel→Ix3→Ix3→ℝ) (x : SpaceModel) (e : ℝ) (hE : 0≤e)
    (hB : ∀ i j,|B x i j|≤e) :
    (actualNewtonMatrixContraction B P x)^2≤(9*e^2)*actualNewtonMatrixSquared P x := by
  let b := fun ij : Ix3×Ix3=>B x ij.1 ij.2
  let p := fun ij : Ix3×Ix3=>P x ij.1 ij.2
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ix3×Ix3)) b p
  have Er : (∑ ij : Ix3×Ix3,b ij*p ij)=actualNewtonMatrixContraction B P x := by
    rw [Fintype.sum_prod_type]
    rfl
  have Ep : (∑ ij : Ix3×Ix3,(p ij)^2)=actualNewtonMatrixSquared P x := by
    rw [Fintype.sum_prod_type]
    rfl
  have Eb : (∑ ij : Ix3×Ix3,(b ij)^2)≤9*e^2 := by
    calc
      _ ≤ ∑ _ij : Ix3×Ix3,e^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := (sq_le_sq₀ (abs_nonneg _) hE).2 (hB i.1 i.2)
        rwa [sq_abs] at h
      _ = _ := by simp
  rw [Er,Ep] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right Eb (Finset.sum_nonneg (fun _ _=>
    Finset.sum_nonneg (fun _ _=>sq_nonneg _))))

theorem actualNewton_matrix_L2_fixed_point_unique
    (B P Q : SpaceModel→Ix3→Ix3→ℝ) (e : ℝ) (hE : 0≤e) (small : 9*e^2<1)
    (hB : ∀ᵐ x ∂(volume : Measure SpaceModel),∀ i j,|B x i j|≤e)
    (hp : Integrable (actualNewtonMatrixSquared (P-Q)) volume)
    (hb : AEStronglyMeasurable (fun x=>(actualNewtonMatrixContraction B (P-Q) x)^2)
      (volume : Measure SpaceModel))
    (eq : (∫ x,actualNewtonMatrixSquared (P-Q) x)=
      ∫ x,(actualNewtonMatrixContraction B (P-Q) x)^2) :
    ∀ᵐ x ∂(volume : Measure SpaceModel),∀ i j,P x i j=Q x i j := by
  let H := actualNewtonMatrixSquared (P-Q)
  let a := (∫ x,H x)
  let M := fun x=>(actualNewtonMatrixContraction B (P-Q) x)^2
  have b : ∀ᵐ x ∂(volume : Measure SpaceModel),M x≤(9*e^2)*H x :=
    hB.mono (fun x hx=>actualNewton_matrix_L2_point_price B (P-Q) x e hE hx)
  have iM : Integrable M volume := (hp.const_mul (9*e^2)).mono' hb
    (b.mono (fun x h=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h))
  have H₀ (x : SpaceModel) : 0≤H x := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have H₁ : a≤(9*e^2)*a := by
    have z := integral_mono_ae iM (hp.const_mul (9*e^2)) b
    rw [integral_const_mul] at z
    change (∫ x,M x)≤(9*e^2)*a at z
    exact eq.trans_le z
  have az : a=0 := by
    have q : 0≤a := integral_nonneg H₀
    by_contra h
    have q' : 0<a := lt_of_le_of_ne q (Ne.symm h)
    have I := mul_lt_mul_of_pos_right small q'
    linarith only [I,H₁]
  have E := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ H₀) hp).mp az
  filter_upwards [E] with x hx i j
  have R : (P x i j-Q x i j)^2≤H x := by
    unfold H actualNewtonMatrixSquared
    refine (Finset.single_le_sum (fun k _=>sq_nonneg ((P-Q) x i k)) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun t _=>sq_nonneg ((P-Q) x k t)))
      (Finset.mem_univ i)
  rw [hx] at R
  change (P x i j-Q x i j)^2≤(0:ℝ) at R
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm R (sq_nonneg _)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_matrix_L2_point_price
#print axioms EMClassification.Tod4.actualNewton_matrix_L2_fixed_point_unique
