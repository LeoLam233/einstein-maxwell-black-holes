import C30RSeatEndsTheTrueHorizontalTimeDirectionOfTheSameExtremeRankOneMetricHasItsStrictNegativeSquareAndItsActualMovingAngularLegForEveryPositiveRadiusR2

/-! Read the actual unit normal already registered for the graph.
Its metric dual is a multiple of the written clock covector, so the
signed choice of normal need not be solved again to read the vanishing
Killing lapse. The pressure used below is the inverse time component
in that very same adapted graph frame. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 StationaryTransform StationaryRicci ChartCovariance
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem the_same_symmetric_physical_matrix_dual_is_its_original_bilinear_read
    (A : Matrix Ix4 Ix4 ℝ) (s : A.transpose=A) (n v : Ix4→ℝ) :
    frameTwoEval A n v=(A *ᵥ n) ⬝ᵥ v := by
  calc
    _=(A.transpose *ᵥ n) ⬝ᵥ v := by
      simp only [frameTwoEval,dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul,Matrix.transpose_apply]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_ := by rw [s]

theorem the_same_registered_unit_graph_normal_measures_the_squared_original_stationary_lapse_by_its_own_inverse_pressure_and_transverse_clock_column
    (A : Matrix Ix4 Ix4 ℝ) (n T : Ix4→ℝ)
    (sym : A.transpose=A) (nz : IsUnit A.det)
    (unit : frameTwoEval A n n= -1)
    (orth : ∀i : Ix3,frameTwoEval A n (eAxis i.succ).ofLp=0) :
    -(A⁻¹ 0 0)*(frameTwoEval A n T)^2=(T 0)^2 := by
  let w : Ix4→ℝ := A *ᵥ n
  have dual (v : Ix4→ℝ) : frameTwoEval A n v=w ⬝ᵥ v :=
    the_same_symmetric_physical_matrix_dual_is_its_original_bilinear_read A sym n v
  have axial (i : Ix4) : w ⬝ᵥ (eAxis i).ofLp=w i := by
    simp [dotProduct,eAxis,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
  have wz (i : Ix3) : w i.succ=0 := by
    have h := orth i
    rw [dual,axial] at h
    exact h
  have w1 : w 1=0 := wz 0
  have w2 : w 2=0 := wz 1
  have w3 : w 3=0 := wz 2
  have dot (v : Ix4→ℝ) : w ⬝ᵥ v=w 0*v 0 := by
    simp [dotProduct,Fin.sum_univ_four,w1,w2,w3]
  have recover : A⁻¹ *ᵥ w=n := by
    change A⁻¹ *ᵥ (A *ᵥ n)=n
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A nz,Matrix.one_mulVec]
  have n0 : n 0=A⁻¹ 0 0*w 0 := by
    have h := congrArg (fun v : Ix4→ℝ=>v 0) recover.symm
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,w1,w2,w3] using h
  have norm : -(A⁻¹ 0 0)*(w 0)^2=1 := by
    have h := unit
    rw [dual,dot,n0] at h
    have flip := congrArg (fun x:ℝ=> -x) h
    convert flip using 1 <;> ring
  calc
    -(A⁻¹ 0 0)*(frameTwoEval A n T)^2 =
        (-(A⁻¹ 0 0)*(w 0)^2)*(T 0)^2 := by rw [dual,dot]; ring
    _=(T 0)^2 := by rw [norm,one_mul]

theorem the_same_extreme_graph_normal_lapse_converges_to_zero_from_its_inverse_pressure_margin_and_its_true_small_transverse_killing_column
    {I : Type*} (l : Filter I) (A : I→Matrix Ix4 Ix4 ℝ) (n T : I→Ix4→ℝ)
    (p : ℝ) (pp : 0<p)
    (price : ∀ᶠ j in l,
      (A j).transpose=A j ∧ IsUnit (A j).det ∧ frameTwoEval (A j) (n j) (n j)= -1 ∧
      (∀i : Ix3,frameTwoEval (A j) (n j) (eAxis i.succ).ofLp=0) ∧
      p≤ -((A j)⁻¹ 0 0))
    (time : Tendsto (fun j=>T j 0) l (𝓝 0)) :
    Tendsto (fun j=> -frameTwoEval (A j) (n j) (T j)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := Real.sqrt p*ε
  have dp : 0<δ := mul_pos (Real.sqrt_pos.mpr pp) he
  have near := (Metric.tendsto_nhds.mp time) δ dp
  filter_upwards [price,near] with j hj hs
  obtain ⟨sy,det,un,orth,hp⟩:=hj
  let L := frameTwoEval (A j) (n j) (T j)
  have sq := the_same_registered_unit_graph_normal_measures_the_squared_original_stationary_lapse_by_its_own_inverse_pressure_and_transverse_clock_column
    (A j) (n j) (T j) sy det un orth
  have cost : p*L^2≤(T j 0)^2 :=
    (mul_le_mul_of_nonneg_right hp (sq_nonneg L)).trans (le_of_eq sq)
  have small : |T j 0|<δ := by simpa only [Real.dist_eq,sub_zero] using hs
  have δsq : δ^2=p*ε^2 := by simp only [δ,mul_pow,Real.sq_sqrt pp.le]
  have st : (T j 0)^2<p*ε^2 := by
    rw [←δsq,←sq_abs (T j 0)]
    nlinarith only [mul_pos (sub_pos.mpr small) (add_pos_of_nonneg_of_pos (abs_nonneg (T j 0)) dp)]
  have out : |L|<ε := by
    by_contra! bad
    have sqbig : ε^2≤L^2 := by
      rw [←sq_abs L]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bad) (add_nonneg (abs_nonneg L) he.le)]
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left sqbig pp.le).trans cost)) st
  simpa only [Real.dist_eq,sub_zero,abs_neg] using out

#print axioms the_same_registered_unit_graph_normal_measures_the_squared_original_stationary_lapse_by_its_own_inverse_pressure_and_transverse_clock_column
#print axioms the_same_extreme_graph_normal_lapse_converges_to_zero_from_its_inverse_pressure_margin_and_its_true_small_transverse_killing_column
end
end EMClassification.Tod3.C30RSeatFlux
