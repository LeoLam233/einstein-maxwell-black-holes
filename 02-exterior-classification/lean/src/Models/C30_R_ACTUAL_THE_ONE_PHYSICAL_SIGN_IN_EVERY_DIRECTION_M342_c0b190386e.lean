import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_ORIGINAL_SHIFT_SELECTS_A_SINGLE_PROPER_POLAR_FRAME_AND_CONSTANT_PHYSICAL_ANGULAR_SPEED_BEFORE_READING_ANY_MAGNETIC_HEIGHT_M62
import TOD2_C30R_ACTUAL_THE_ORIGINAL_SIGNED_MAGNETIC_ERNST_HEIGHT_IS_READ_ON_THE_ENTIRE_DEVELOPED_EXTERIOR_IN_EITHER_HANDEDNESS_WITH_THE_PHYSICAL_DETERMINANT_AND_NO_POLAR_EXCEPTIONS_M275
/-! Fix *one* polar frame for the whole physical shell. The old time is not reflected. The parity forced by the original signed Ernst scalar is absorbed by spatial antipodality: the spin is axial, whereas its height is a pseudoscalar. This works also for a=0 and on both axes/equator. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped ContDiff Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

private def knShellSpatialCentralParity :SpaceModel≃ₗᵢ[ℝ]SpaceModel:={
  toLinearEquiv:={
    toFun:=fun x=> -x
    invFun:=fun x=> -x
    left_inv:=neg_neg
    right_inv:=neg_neg
    map_add':=fun x y=>by simp [add_comm]
    map_smul':=fun r x=>by simp}
  norm_map':=norm_neg}

theorem kn_actual_the_global_signed_original_Ernst_height_itself_and_the_true_angular_shift_select_a_single_polar_frame_even_on_the_equator_and_axes_and_return_exactly_the_same_nonnegative_dimensionful_spin_component
    {B:Type*} [TopologicalSpace B] (e:OpenPartialHomeomorph B SpaceModel) (c:SpaceModel) (v:V3)
    (X:SpaceModel→SpaceModel) (b:B→ℝ) (μ d speed ε:ℝ) (mp:0<μ) (dn:0≤d) (sg:0≤speed)
    (vs:speed^2=sq3 v) (hand:ε=1 ∨ ε= -1) (scope:e.target=actualRecoveryRadialExterior c (μ*d))
    (gen:∀y∈e.target,(X y).ofLp=cross3 v (y-c).ofLp)
    (signed:∀q,b q=ε*(μ*dot3 v ((dist (e q) c)⁻¹ • (e q-c).ofLp))):
    ∃R:SpaceModel≃ₗᵢ[ℝ]SpaceModel,
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε ∧
      ∀ρ θ φ:ℝ,μ*d<ρ→
        let n:=R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))
        let y:=c+ρ • n
        y∈e.target ∧ dist y c=ρ ∧
        b (e.symm y)= -(μ*speed)*Real.cos θ ∧
        X y=ρ • R (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi θ φ)) ∧
        μ • X y=ρ • R (WithLp.toLp 2 ((-(μ*speed)) • actualRoundAngularPhi θ φ)):=by
  obtain ⟨w,F,wp,ws,det,aligned⟩:=kn_actual_the_same_proper_counterrotated_frame_realizes_the_original_signed_axis_height_and_true_azimuthal_field v
  have ww:w=speed:=by nlinarith only [ws,vs,wp,sg]
  subst w
  have frame:∃R:SpaceModel≃ₗᵢ[ℝ]SpaceModel,
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε ∧
      ∀k, R k=ε • F k:=by
    rcases hand with pos|neg
    · rw [pos]
      exact ⟨F,det,fun k=>(one_smul ℝ (F k)).symm⟩
    · rw [neg]
      let R:=F.trans knShellSpatialCentralParity
      have eq(k:SpaceModel):R k= -F k:=rfl
      have mat:actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap=
          -actualSpatialTransferMatrix F.toContinuousLinearEquiv.toContinuousLinearMap:=by
        ext i j
        rw [actual_spatial_transfer_axis]
        change R (endUnitAxis j) i= -(actualSpatialTransferMatrix F.toContinuousLinearEquiv.toContinuousLinearMap i j)
        rw [eq,actual_spatial_transfer_axis]
        rfl
      refine ⟨R,?_,fun k=>(eq k).trans (neg_one_smul ℝ (F k)).symm⟩
      rw [mat,Matrix.det_neg,det]
      norm_num
  obtain ⟨R,detR,sgn⟩:=frame
  refine ⟨R,detR,?_⟩
  intro ρ θ φ hi n y
  let n₀:=WithLp.toLp 2 (actualRoundAngularPoint θ φ)
  let a₀:=WithLp.toLp 2 ((-speed) • actualRoundAngularPhi θ φ)
  have nrm:‖n‖=1:=by
    change ‖R n₀‖=1
    rw [LinearIsometryEquiv.norm_map]
    have len:‖n₀‖^2=1:=by
      rw [←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
      exact (actual_round_angular_metric_all_slots θ φ).1
    exact (sq_eq_one_iff.mp len).resolve_right (fun h=>by have nn:=norm_nonneg n₀;linarith only [h,nn])
  have rp:0<ρ:=lt_of_le_of_lt (mul_nonneg mp.le dn) hi
  have rr:y-c=ρ • n:=add_sub_cancel_left c _
  have dist':dist y c=ρ:=by rw [dist_eq_norm,rr,norm_smul,Real.norm_of_nonneg rp.le,nrm,mul_one]
  have h:y∈e.target:=by rw [scope];change μ*d<dist y c;rwa [dist']
  have rn:ρ⁻¹ • (y-c).ofLp=n.ofLp:=by
    rw [rr]
    change ρ⁻¹ • (ρ • n.ofLp)=n.ofLp
    rw [smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  have bq:=signed (e.symm y)
  rw [e.right_inv h,dist',rn] at bq
  have ang:=aligned θ φ
  have ah:ε*dot3 v n.ofLp= -speed*Real.cos θ:=by
    change ε*dot3 v (R n₀).ofLp=_
    rw [sgn]
    rcases hand with pos|neg
    · rw [pos,one_smul,one_mul];exact ang.2
    · rw [neg,neg_one_smul]
      change (-1:ℝ)*dot3 v (-(F n₀).ofLp)=_
      have dneg:dot3 v (-(F n₀).ofLp)= -dot3 v (F n₀).ofLp:=by simp [dot3]; ring
      rw [dneg,neg_one_mul,neg_neg];exact ang.2
  have cross:cross3 v n.ofLp=(R a₀).ofLp:=by
    change cross3 v (R n₀).ofLp=(R a₀).ofLp
    rw [sgn,sgn]
    rcases hand with pos|neg
    · rw [pos,one_smul,one_smul];exact ang.1
    · rw [neg,neg_one_smul,neg_one_smul]
      change cross3 v (-(F n₀).ofLp)= -(F a₀).ofLp
      rw [←ang.1]
      ext i
      fin_cases i <;> simp [cross3] <;> ring
  have Xr:X y=ρ • R a₀:=by
    have read:=gen y h
    rw [rr] at read
    ext i
    have val:=congrFun read i
    change X y i=ρ*(R a₀ i)
    rw [←show cross3 v n.ofLp i=R a₀ i from congrFun cross i]
    change X y i=ρ*(cross3 v n.ofLp i)
    change X y i=cross3 v (ρ • n.ofLp) i at val
    rw [val]
    fin_cases i <;> simp [cross3] <;> ring
  refine ⟨h,dist',?_,Xr,?_⟩
  · rw [bq]
    linear_combination μ*ah
  · rw [Xr,smul_comm μ ρ,←map_smul]
    congr 2
    ext i
    change μ*((-speed)*actualRoundAngularPhi θ φ i)=(-(μ*speed))*actualRoundAngularPhi θ φ i
    ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_global_signed_original_Ernst_height_itself_and_the_true_angular_shift_select_a_single_polar_frame_even_on_the_equator_and_axes_and_return_exactly_the_same_nonnegative_dimensionful_spin_component
