import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_C1_FAR_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_UNIFORM_CAP
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A joint radius and price for the actual three coefficients of a single
pressure test field, with genuine C¹ in all three coefficients. -/
theorem OriginalKIDEndContext.other_end_actual_native_raised_three_slots_of_one_pressure
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    let U := fun x => WithLp.toLp 2 (fun i : Ix3 =>
      otherEndNativeRaisedTimeRow s dual i
        (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x))
    ∃ R ≥ max Q.R 1, ∃ P > 0, ∃ D > 0, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ i : Ix3, ContDiffAt ℝ 1 (fun y => U y i) x ∧ |U x i| ≤ P ∧
        ‖fderiv ℝ (fun y => U y i) x‖ ≤ D*‖x‖^(-1-Q.selectedEnd.exponent) := by
  intro U
  classical
  obtain ⟨r,hr,hReg⟩ := Q.other_end_actual_native_raised_time_row_is_C1_far s dual
  obtain ⟨u,hu⟩ := Q.other_end_actual_native_raised_time_row_uniform_cap s dual
  obtain ⟨b,hb⟩ := hu 1 zero_lt_one
  choose T C hC hD using fun i : Ix3 => Q.other_end_actual_native_raised_time_row_first_price s dual i
  let R := max (max r b) (∑ i : Ix3, |T i|)
  let D := 1+∑ i : Ix3, C i
  have hRr : r ≤ R := (le_max_left r b).trans (le_max_left _ _)
  have hRb : b ≤ R := (le_max_right r b).trans (le_max_left _ _)
  have hTi (i : Ix3) : T i ≤ R := (le_abs_self (T i)).trans
    ((Finset.single_le_sum (f:=fun j : Ix3 => |T j|) (fun j _ => abs_nonneg (T j))
      (Finset.mem_univ i)).trans (le_max_right _ _))
  have hDi (i : Ix3) : C i ≤ D :=
    (Finset.single_le_sum (f:=C) (fun j _ => (hC j).le) (Finset.mem_univ i)).trans (by dsimp [D]; linarith)
  refine ⟨R,hr.trans hRr,‖u‖+1,by positivity,D,?_,?_⟩
  · exact (hC (0:Ix3)).trans_le (hDi 0)
  intro x hx i
  have hUnit : ‖U x‖ ≤ ‖u‖+1 :=
    calc
      ‖U x‖ = ‖(U x-u)+u‖ := by rw [sub_add_cancel]
      _ ≤ ‖U x-u‖+‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖+1 := by linarith only [hb x (hRb.trans_lt hx)]
  have hi : |U x i| ≤ ‖U x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U x) i
  exact ⟨hReg x (hRr.trans_lt hx) i,hi.trans hUnit,
    (hD i x ((hTi i).trans_lt hx)).2.trans
      (mul_le_mul_of_nonneg_right (hDi i) (Real.rpow_nonneg (norm_nonneg _) _))⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_raised_three_slots_of_one_pressure
