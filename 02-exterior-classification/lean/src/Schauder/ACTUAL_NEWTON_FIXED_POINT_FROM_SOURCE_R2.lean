import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_FIXED_POINT
import TOD4_SCHAUDER_NEWTON_ACTUAL_TWO_SCALE_ERROR_R3
/-! Actual Schauder fixed point on the same local matrix error
B=χ(I-A) and H. This is the true singular integral of the same
scalar H+B:P, not an independent solution operator. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def actualNewtonSchauderMap
    (H : SpaceModel→ℝ) (B P : ActualNewtonMatrixField) : ActualNewtonMatrixField :=
  actualNewtonCompensatedHessian (H+actualNewtonMatrixContraction B P)

theorem actualNewton_scalar_Holder_add
    (u v : SpaceModel→ℝ) (α C D : ℝ)
    (hu : actualNewtonScalarHolderBound α C u) (hv : actualNewtonScalarHolderBound α D v) :
    actualNewtonScalarHolderBound α (C+D) (u+v) := by
  constructor
  · intro x
    exact (abs_add_le _ _).trans (add_le_add (hu.1 x) (hv.1 x))
  · intro x y
    change |u x+v x-(u y+v y)|≤_
    rw [show u x+v x-(u y+v y)=(u x-u y)+(v x-v y) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hu.2 x y) (hv.2 x y))).trans_eq (by ring)

theorem actualNewton_scalar_support_add
    (u v : SpaceModel→ℝ) (A : Set SpaceModel) (hA : IsClosed A)
    (hu : tsupport u⊆A) (hv : tsupport v⊆A) :
    tsupport (u+v)⊆A := by
  apply closure_minimal _ hA
  intro x hx
  by_contra h
  exact hx (by
    change u x+v x=0
    rw [image_eq_zero_of_notMem_tsupport (fun q=>h (hu q)),
      image_eq_zero_of_notMem_tsupport (fun q=>h (hv q)),add_zero])

theorem actualNewton_true_Holder_schauder_fixed_point
    (S α : ℝ) (hα : 0<α) (hα₁ : α<1) :
    ∃ D≥0,∀ (H : SpaceModel→ℝ) (B : ActualNewtonMatrixField) (Ch e : ℝ),0≤Ch → 0≤e →
    tsupport H⊆closedBall (0:SpaceModel) S →
    (∀ x∉closedBall (0:SpaceModel) S,∀ i j,B x i j=0) →
    actualNewtonScalarHolderBound α Ch H → actualNewtonHolderMatrixBound α e B →
    18*D*e<1 →
    ∃ P : ActualNewtonMatrixField,actualNewtonSchauderMap H B P=P ∧
      actualNewtonHolderMatrixBound α ((D*Ch)/(1-18*D*e)) P := by
  obtain ⟨D,hD,operator⟩ := actualNewton_fixed_support_bounded_Holder_matrix S α hα hα₁
  refine ⟨D,hD,?_⟩
  intro H B Ch e hCh he hH hB HH BH hsmall
  let T := actualNewtonSchauderMap H B
  let F := fun P=>H+actualNewtonMatrixContraction B P
  let A := closedBall (0:SpaceModel) S
  let q := 18*D*e
  have hq : 0≤q := by dsimp only [q]; positivity
  have A₀ : IsClosed A := isClosed_closedBall
  have fo : F 0=H := by
    funext x
    simp [F,actualNewtonMatrixContraction]
  have Fsup (P : ActualNewtonMatrixField) : tsupport (F P)⊆A :=
    actualNewton_scalar_support_add H (actualNewtonMatrixContraction B P) A A₀ hH
      (actualNewton_matrix_contraction_keeps_support B P A A₀ hB)
  have bd (P : ActualNewtonMatrixField) (C : ℝ) (hC : 0≤C)
      (HP : actualNewtonHolderMatrixBound α C P) :
      actualNewtonScalarHolderBound α (Ch+18*e*C) (F P) := by
    obtain ⟨sup,hold⟩ := actualNewton_matrix_contraction_Holder_prices B P α e C he hC BH HP
    exact actualNewton_scalar_Holder_add H (actualNewtonMatrixContraction B P) α Ch (18*e*C)
      HH ⟨fun x=>(sup x).trans (by nlinarith only [mul_nonneg he hC]),hold⟩
  have raw (P : ActualNewtonMatrixField) (C : ℝ) (HP : actualNewtonHolderMatrixBound α C P)
      (x : SpaceModel) (i j : Ix3) :
      Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource (F P) x y) volume := by
    have hC : 0≤C := (abs_nonneg _).trans (HP.1 0 0 0)
    have H' := bd P C hC HP
    have c := actualNewton_scalarHolder_continuous (F P) α _ hα H'.2
    exact actualNewton_compensated_raw_integrable (F P) c.measurable x α S (Ch+18*e*C) (Ch+18*e*C) hα (Fsup P)
      (by positivity) H'.1 (by positivity)
      (fun y=>by simpa only [show x-y-x= -y by abel,norm_neg] using H'.2 (x-y) x) i j
  have start : actualNewtonHolderMatrixBound α (D*Ch) (T 0) := by
    change actualNewtonHolderMatrixBound α (D*Ch) (actualNewtonCompensatedHessian (F 0))
    rw [fo]
    exact operator H Ch hCh HH hH
  have preserve (P : ActualNewtonMatrixField) :
      (∃ C≥0,actualNewtonHolderMatrixBound α C P) →
      ∃ C≥0,actualNewtonHolderMatrixBound α C (T P) := by
    rintro ⟨C,hC,HP⟩
    have Q : 0≤Ch+18*e*C := by positivity
    exact ⟨D*(Ch+18*e*C),by positivity,operator (F P) _ Q (bd P C hC HP) (Fsup P)⟩
  have diff (U V : ActualNewtonMatrixField) (a b d : ℝ) (hd : 0≤d)
      (ha : actualNewtonHolderMatrixBound α a U) (hb : actualNewtonHolderMatrixBound α b V)
      (h : actualNewtonHolderMatrixBound α d (U-V)) :
      actualNewtonHolderMatrixBound α (q*d) (T U-T V) := by
    let W := actualNewtonMatrixContraction B (U-V)
    have ws : tsupport W⊆A := actualNewton_matrix_contraction_keeps_support B (U-V) A A₀ hB
    obtain ⟨S₀,C₀⟩ := actualNewton_matrix_contraction_Holder_prices B (U-V) α e d he hd BH h
    have H' : actualNewtonScalarHolderBound α (18*e*d) W :=
      ⟨fun x=>(S₀ x).trans (by nlinarith only [mul_nonneg he hd]),C₀⟩
    have p : actualNewtonHolderMatrixBound α (D*(18*e*d)) (actualNewtonCompensatedHessian W) :=
      operator W _ (by positivity) H' ws
    have E : F U-F V=W := by
      rw [show W=actualNewtonMatrixContraction B U-actualNewtonMatrixContraction B V from
        actualNewton_matrix_contraction_sub B U V]
      funext x
      dsimp [F]
      ring
    have z : T U-T V=actualNewtonCompensatedHessian W := by
      funext x i j
      change actualNewtonCompensatedHessian (F U) x i j-actualNewtonCompensatedHessian (F V) x i j=_
      rw [←actualNewton_compensated_sub_same (F U) (F V) x i j (raw U a ha x i j) (raw V b hb x i j),E]
    rw [z,show q*d=D*(18*e*d) by dsimp only [q]; ring]
    exact p
  exact actualNewton_boundedHolder_fixed_point T α q (D*Ch) hq hsmall (mul_nonneg hD hCh) start preserve diff

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_scalar_Holder_add
#print axioms EMClassification.Tod4.actualNewton_scalar_support_add
#print axioms EMClassification.Tod4.actualNewton_true_Holder_schauder_fixed_point
