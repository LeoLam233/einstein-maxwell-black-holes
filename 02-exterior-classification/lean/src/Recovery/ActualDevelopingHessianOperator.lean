import integration_tod3.RecoveryActualDevelopingHessian
import integration_tod3.RecoveryActualOuterChordEstimate

/-! Exact native Cartesian operator norm for the developing Hessian,
with the Christoffel price paid by one metric derivative from the
same metric and coframe. No derivative-weight proxy is introduced. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_recovery_cartesian_coordinate_le_norm (v : SpaceModel) (i : Ix3) :
    |v i|≤‖v‖ := by
  have H : (v i)^2≤∑ j : Ix3,(v j)^2 :=
    Finset.single_le_sum (fun j _=>sq_nonneg (v j)) (Finset.mem_univ i)
  rw [←EuclideanSpace.real_norm_sq_eq,←sq_abs] at H
  by_contra! z
  have hn : 0≤‖v‖ := norm_nonneg v
  have N : 0 < (|v i|-‖v‖)*(|v i|+‖v‖) :=
    mul_pos (sub_pos.mpr z) (add_pos_of_pos_of_nonneg (hn.trans_lt z) hn)
  nlinarith only [H,N]

theorem actual_recovery_cartesian_bound_from_coordinate_slots (v : SpaceModel)
    (Q : ℝ) (_Q0 : 0≤Q) (H : ∀ i,|v i|≤Q) : ‖v‖≤3*Q := by
  rw [←sum_smul_endUnitAxis v]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _i : Ix3,Q := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,actual_recovery_end_axis_norm,mul_one,Real.norm_eq_abs]
      exact H i
    _=_ := by simp only [Fin.sum_univ_three]; ring
  -- the nonnegative constant is implicit in the coordinate bounds

theorem actual_recovery_operator_bound_from_axes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : SpaceModel→L[ℝ]E)
    (Q : ℝ) (Q0 : 0≤Q) (H : ∀ i,‖L (endUnitAxis i)‖≤Q) :
    ‖L‖≤3*Q := by
  apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
  intro v
  have E := congrArg L (sum_smul_endUnitAxis v)
  rw [map_sum] at E
  simp only [map_smul] at E
  rw [←E]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _k : Ix3,‖v‖*Q := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (actual_recovery_cartesian_coordinate_le_norm v i) (H i) (norm_nonneg _) (norm_nonneg _)
    _=3*Q*‖v‖ := by simp only [Fin.sum_univ_three]; ring

theorem actual_recovery_cartesian_Hessian_slot
    (Y : SpaceModel→SpaceModel) (x : SpaceModel) (H : ContDiffAt ℝ 2 Y x) (a i j : Ix3) :
    (fderiv ℝ (fderiv ℝ Y) x (endUnitAxis i) (endUnitAxis j)) a=
      normCutSpatialPartial (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x i := by
  let U := ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis j)
  let E : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) a
  have C := (H.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have D := ((E.comp U).hasFDerivAt.comp x C.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>fderiv ℝ Y y (endUnitAxis j) a) x=_ at D
  unfold normCutSpatialPartial
  rw [D]
  rfl

theorem actual_recovery_developing_Hessian_operator_price
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z : SpaceModel→Spin)
    (Y : SpaceModel→SpaceModel)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) Ω)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinCov h i z y=0)
    (dev : ∀ y∈Ω,HasFDerivAt Y
      (actualNativeCoframeVector (actualNativeParallelSpinCoframe h z y)) y)
    (x : SpaceModel) (hx : x∈Ω) (YD : ContDiffAt ℝ 2 Y x) (U : sqSpin (z x)=1)
    (L K B : ℝ) (L0 : 0≤L) (K0 : 0≤K) (B0 : 0≤B)
    (diag : ∀ j,h x j j≤L^2) (inv : ∀ i j,|((h x)⁻¹) i j|≤K)
    (der : ∀ i j k,|normCutSpatialPartial (fun y=>h y i j) x k|≤B) :
    ‖fderiv ℝ (fderiv ℝ Y) x‖≤(729/2)*L*K*B := by
  let D := fderiv ℝ (fderiv ℝ Y) x
  let Q := (27/2)*L*K*B
  have Q0 : 0≤Q := by unfold Q; positivity
  have V (i j : Ix3) : ‖D (endUnitAxis i) (endUnitAxis j)‖≤3*Q := by
    refine actual_recovery_cartesian_bound_from_coordinate_slots _ Q Q0 (fun a=>?_ )
    change |(fderiv ℝ (fderiv ℝ Y) x (endUnitAxis i) (endUnitAxis j)) a|≤Q
    rw [actual_recovery_cartesian_Hessian_slot Y x YD a i j]
    exact actual_developing_same_written_Hessian_price Ω O h z Y H S P Z par dev x hx U
      L K B L0 K0 B0 diag inv der a i j
  have E (i : Ix3) : ‖D (endUnitAxis i)‖≤3*(3*Q) :=
    actual_recovery_operator_bound_from_axes _ _ (by positivity) (V i)
  have T : ‖D‖≤3*(3*(3*Q)) :=
    actual_recovery_operator_bound_from_axes _ _ (by positivity) E
  refine T.trans_eq ?_
  unfold Q
  ring

#print axioms actual_recovery_operator_bound_from_axes
#print axioms actual_recovery_cartesian_Hessian_slot
#print axioms actual_recovery_developing_Hessian_operator_price
end
end EMClassification.Tod3.Recovery
