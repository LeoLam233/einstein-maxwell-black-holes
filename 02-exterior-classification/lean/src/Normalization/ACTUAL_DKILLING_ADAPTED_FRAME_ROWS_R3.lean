import TOD2_NORM_REAL_STATIONARY_FRAME_MATRIX_R4
import TOD2_NORM_ACTUAL_KILLING_TWO_ORDINARY_PRICE_R2
import TOD2_NORM_TWIST_SAME_PHYSICAL_ROWS_R5
import TOD2_NORM_TRUE_UNIT_SHIFT_FRAME_R4

/-! Evaluate the true dt∧df+db in the same columns
(T,Y,e₁,e₂) using the actual Cartesian axis derivatives. -/
namespace EMClassification
open Matrix Set Filter Function Tod4
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 3700000
local notation "E" => SpaceModel

theorem norm_actual_Killing_twoform_adapted_native_rows
    (f:E→ℝ) (b:E→Ix3→ℝ) (x:E) (Y e₁ e₂:Fin 3→ℝ) :
    let J := normOriginalStationaryFrameColumns Y e₁ e₂
    let K := normActualNormalizedKillingTwoOnCut f b x
    let df := fun i:Ix3=>normActualOrdinaryPartial f (endUnitAxis i) x
    let B := fun i j:Ix3=>normStationaryActualShiftCurl b x i j
    normTwistTwoForm (df ⬝ᵥ Y) (df ⬝ᵥ e₁) (df ⬝ᵥ e₂)
        (normOriginalSpatialPair B e₁ e₂) (normOriginalSpatialPair B Y e₁)
        (normOriginalSpatialPair B Y e₂)=Jᵀ*K*J := by
  intro J K df B
  have Kskew : Kᵀ= -K := by
    ext i j
    change K j i= -K i j
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases ?_ (fun c=>?_) j
      · simp [K,normActualNormalizedKillingTwoOnCut]
      · rfl
    · refine Fin.cases ?_ (fun c=>?_) j
      · change df a= -(-df a)
        rw [neg_neg]
      · change normStationaryActualShiftCurl b x c a= -normStationaryActualShiftCurl b x a c
        unfold normStationaryActualShiftCurl
        ring
  let C := Jᵀ*K*J
  have Cs : Cᵀ= -C := by
    unfold C
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Kskew,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have sk (i j:Ix4) : C j i= -C i j := congrArg (fun A:FourMatrix=>A i j) Cs
  have dg (i:Ix4) : C i i=0 := by linarith only [sk i i]
  have comp (i j:Ix4) : C i j=
      J 0 i*(df ⬝ᵥ (fun a:Ix3=>J a.succ j)) -
      J 0 j*(df ⬝ᵥ (fun a:Ix3=>J a.succ i)) +
      normOriginalSpatialPair B (fun a:Ix3=>J a.succ i) (fun a:Ix3=>J a.succ j) := by
    unfold C
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,K,normActualNormalizedKillingTwoOnCut,
      Fin.cases_zero,Fin.cases_succ,normOriginalSpatialPair,Matrix.mulVec,dotProduct,df,B]
    ring
  have c01 : C 0 1=df ⬝ᵥ Y := by rw [comp];simp [J,normOriginalStationaryFrameColumns,normOriginalSpatialPair]
  have c02 : C 0 2=df ⬝ᵥ e₁ := by rw [comp];simp [J,normOriginalStationaryFrameColumns,normOriginalSpatialPair]
  have c03 : C 0 3=df ⬝ᵥ e₂ := by rw [comp];simp [J,normOriginalStationaryFrameColumns,normOriginalSpatialPair]
  have c12 : C 1 2=normOriginalSpatialPair B Y e₁ := by rw [comp];simp [J,normOriginalStationaryFrameColumns]
  have c13 : C 1 3=normOriginalSpatialPair B Y e₂ := by rw [comp];simp [J,normOriginalStationaryFrameColumns]
  have c23 : C 2 3=normOriginalSpatialPair B e₁ e₂ := by rw [comp];simp [J,normOriginalStationaryFrameColumns]
  change normTwistTwoForm _ _ _ _ _ _=C
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
   | exact (dg _).symm
   | exact c01.symm | exact c02.symm | exact c03.symm
   | exact c12.symm | exact c13.symm | exact c23.symm
   | exact (sk 0 1).trans (congrArg Neg.neg c01) |>.symm
   | exact (sk 0 2).trans (congrArg Neg.neg c02) |>.symm
   | exact (sk 0 3).trans (congrArg Neg.neg c03) |>.symm
   | exact (sk 1 2).trans (congrArg Neg.neg c12) |>.symm
   | exact (sk 1 3).trans (congrArg Neg.neg c13) |>.symm
   | exact (sk 2 3).trans (congrArg Neg.neg c23) |>.symm

end
end EMClassification
#print axioms EMClassification.norm_actual_Killing_twoform_adapted_native_rows
