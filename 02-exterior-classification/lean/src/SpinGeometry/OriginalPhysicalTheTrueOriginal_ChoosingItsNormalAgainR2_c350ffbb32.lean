import TOD4_GRAPH_ACTUAL_FILLING_TRUE_SHEAR_SYMBOL_SLOTS_R2
import C30RSeatSpin.OriginalPhysicalTheSameOriginalUnitNormalHasItsKillingLapsePaidByItsOwnGraphClockComponentAndInversePressure

/-! The actual graph's forward and inverse shear come from the same
height jet. In the original written spacetime axes the unit normal
and its spacelike rest frame have not been reselected. Inverse
pressure reads the same lapse through the transverse clock leg. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 StationaryTransform StationaryRicci ChartCovariance
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem the_same_original_true_graph_shear_pays_its_actual_unit_normal_Killing_lapse_from_the_transverse_clock_leg_before_any_choice_of_sign
    (G : R4) (p : Ix3→ℝ) (ν T : V4) (sym : G.transpose=G) (nonsing : IsUnit G.det)
    (unit : frameTwoEval G ν ν= -1)
    (orth : ∀ i : Ix3,frameTwoEval G ν
      ((actualRankA actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p) 1) *ᵥ (eAxis i.succ).ofLp)=0) :
    -(actualFillingGraphShearedMetric G p)⁻¹ 0 0 * (frameTwoEval G ν T)^2 =
      (T 0-∑ i : Ix3,p i*T i.succ)^2 := by
  let e := actualFillingGraphTimeDirection
  let q := actualFillingGraphSlopeCovector p
  let A := actualRankA e q 1
  let B := actualRankB e q
  let h := actualFillingGraphShearedMetric G p
  have sh : h=A.transpose*G*A := by
    simp only [h,actualFillingGraphShearedMetric,actualRankMetric,one_smul,A,e,q]
  have zero : (∑ i : Ix4,e i*q i)=(1:ℝ)-1 := by
    simp [e,q,actualFillingGraphTimeDirection,actualFillingGraphSlopeCovector]
  have ab : A*B=1 := actual_rank_right_inverse e q 1 one_ne_zero zero
  have aB (v : V4) : A *ᵥ (B *ᵥ v)=v := by rw [Matrix.mulVec_mulVec,ab,Matrix.one_mulVec]
  have sy : h.transpose=h := by
    rw [sh]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
  have hd : IsUnit h.det := by
    change IsUnit (actualFillingGraphShearedMetric G p).det
    rwa [(actualFilling_graph_shear_pressure_no_rescale G p nonsing).1]
  have pull (u v : V4) : frameTwoEval h u v=frameTwoEval G (A *ᵥ u) (A *ᵥ v) := by
    rw [frameTwoEval,frameTwoEval,sh]
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have un : frameTwoEval h (B *ᵥ ν) (B *ᵥ ν)= -1 := by rw [pull,aB,unit]
  have an (i : Ix3) : frameTwoEval h (B *ᵥ ν) (eAxis i.succ).ofLp=0 := by
    rw [pull,aB]
    exact orth i
  have time : (B *ᵥ T) 0=T 0-∑ i : Ix3,p i*T i.succ := by
    change ((1-rankTerm e q) *ᵥ T) 0=_
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    change T 0-(rankTerm e q *ᵥ T) 0=_
    congr 1
    simp only [Matrix.mulVec,dotProduct,rankTerm_slot]
    have e0 : e 0=1 := rfl
    have q0 : q 0=0 := rfl
    have qs (k : Ix3) : q k.succ=p k := rfl
    rw [e0,Fin.sum_univ_succ]
    simp only [one_mul,q0,zero_mul,zero_add,qs]
  have sq :=
    the_same_registered_unit_graph_normal_measures_the_squared_original_stationary_lapse_by_its_own_inverse_pressure_and_transverse_clock_column
      h (B *ᵥ ν) (B *ᵥ T) sy hd un an
  rw [pull,aB,aB,time] at sq
  exact sq

#print axioms the_same_original_true_graph_shear_pays_its_actual_unit_normal_Killing_lapse_from_the_transverse_clock_leg_before_any_choice_of_sign
end
end EMClassification.Tod3.C30RSeatFlux
