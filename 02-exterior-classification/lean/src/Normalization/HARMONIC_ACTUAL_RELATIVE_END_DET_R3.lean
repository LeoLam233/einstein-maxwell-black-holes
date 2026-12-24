import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_TWO_JET_PRODUCT_R3
import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_TWO_POINT_GLOBAL_R2

/-! Actual determinant of the same stationary metric carries
the original relative ordinary two-jet decay. Every term is
the finite Leibniz polynomial at the identical written chart. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def NormActualRelativeEndTwoJet (f:SpaceModel→ℝ) (c:ℝ) (O:Set SpaceModel) (δ A:ℝ) : Prop :=
  ∀x∈O,NormWeightedCartesianJet f c x
    (A*normHarmonicRadius x^(-δ))
    (A*normHarmonicRadius x^(-1-δ))
    (A*normHarmonicRadius x^(-2-δ))

theorem norm_actual_relative_end_two_jet_mul
    (f g:SpaceModel→ℝ) (c d:ℝ) (O:Set SpaceModel) (δ A B:ℝ)
    (δ0:0≤δ) (A0:0≤A) (B0:0≤B)
    (F:NormActualRelativeEndTwoJet f c O δ A) (G:NormActualRelativeEndTwoJet g d O δ B) :
    NormActualRelativeEndTwoJet (fun y=>f y*g y) (c*d) O δ
      (A*(|d|+B)+(|c|+A)*B+2*A*B) := by
  intro x hx
  let ρ:=normHarmonicRadius x
  have r0 := norm_harmonic_radius_positive x
  have r1 : 1≤ρ := by unfold ρ normHarmonicRadius;exact le_add_of_nonneg_right (norm_nonneg _)
  have b : ρ^(-δ)≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) r1 (neg_nonpos.mpr δ0)
  have Q : (ρ^(-1-δ))^2≤ρ^(-2-δ) := by
    rw [pow_two,←Real.rpow_add r0]
    exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [δ0])
  exact norm_actual_relative_two_jet_product f g c d x A B _
    _ _ A0 B0 (Real.rpow_nonneg r0.le _) b (Real.rpow_nonneg r0.le _) (Real.rpow_nonneg r0.le _)
    Q (F x hx) (G x hx)

theorem norm_actual_relative_end_product_two_jet
    {I:Type*} (f:I→SpaceModel→ℝ) (c:I→ℝ) (O:Set SpaceModel) (δ:ℝ) (δ0:0≤δ)
    (W:∀i,∃ A≥0,NormActualRelativeEndTwoJet (f i) (c i) O δ A)
    (s:Finset I) :
    ∃B≥0,NormActualRelativeEndTwoJet (fun y=>∏i∈s,f i y) (∏i∈s,c i) O δ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0,le_rfl,fun x _=>?_⟩
      simp only [Finset.prod_empty,zero_mul]
      refine ⟨contDiffAt_const,by simp,fun i=>?_,fun i j=>?_⟩
      · simp [normActualOrdinaryPartial]
      · have E : normActualOrdinaryPartial (fun _:SpaceModel=>(1:ℝ)) (endUnitAxis i)=(fun _=>0) := by
          funext y;simp [normActualOrdinaryPartial]
        rw [E]
        simp [normActualOrdinaryPartial]
  | @insert i s M H =>
      obtain ⟨B,B0,HB⟩ := H
      obtain ⟨A,A0,HA⟩ := W i
      refine ⟨A*(|∏j∈s,c j|+B)+(|c i|+A)*B+2*A*B,by positivity,?_⟩
      simpa only [Finset.prod_insert M] using norm_actual_relative_end_two_jet_mul (f i)
        (fun y=>∏j∈s,f j y) (c i) (∏j∈s,c j) O δ A B δ0 A0 B0 HA HB

theorem norm_actual_relative_end_determinant_two_jet
    {I:Type*} [Fintype I] [DecidableEq I]
    (g:SpaceModel→Matrix I I ℝ) (g₀:Matrix I I ℝ) (O:Set SpaceModel) (δ:ℝ) (δ0:0≤δ)
    (W:∀i j,∃ A≥0,NormActualRelativeEndTwoJet (fun y=>g y i j) (g₀ i j) O δ A) :
    ∃B≥0,NormActualRelativeEndTwoJet (fun y=>(g y).det) g₀.det O δ B := by
  let c := fun σ:Equiv.Perm I=>((σ.sign:ℤ):ℝ)
  have J (σ:Equiv.Perm I) := norm_actual_relative_end_product_two_jet
     (fun i y=>g y (σ i) i) (fun i=>g₀ (σ i) i) O δ δ0 (fun i=>W (σ i) i) Finset.univ
  choose B B0 H using J
  refine ⟨∑σ:Equiv.Perm I,|c σ| *B σ,Finset.sum_nonneg (fun σ _=>mul_nonneg (abs_nonneg _) (B0 σ)),?_⟩
  intro x hx
  have A (σ:Equiv.Perm I) (_:σ∈(Finset.univ:Finset (Equiv.Perm I))) :
    NormWeightedCartesianJet (fun y=>c σ*∏i:I,g y (σ i) i) (c σ*∏i:I,g₀ (σ i) i) x
      ((|c σ| *B σ)*normHarmonicRadius x^(-δ))
      ((|c σ| *B σ)*normHarmonicRadius x^(-1-δ))
      ((|c σ| *B σ)*normHarmonicRadius x^(-2-δ)) := by
    simpa only [mul_assoc] using norm_weighted_cartesianJet_scale (c σ) _ _ x _ _ _ (H σ x hx)
  have E := norm_weighted_cartesianJet_sum Finset.univ _ _ x _ _ _ A
  simpa only [Matrix.det_apply',c,Finset.sum_mul] using E

end
end EMClassification
#print axioms EMClassification.norm_actual_relative_end_two_jet_mul
#print axioms EMClassification.norm_actual_relative_end_product_two_jet
#print axioms EMClassification.norm_actual_relative_end_determinant_two_jet
