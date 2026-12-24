import TOD2_FORWARD_KN_ACTUAL_THE_PROJECTED_TRUE_ELECTROVAC_CONNECTION_ON_A_MOVING_HORIZONTAL_FRAME_EVERYWHERE_EQUALS_THE_ORIGINAL_SPATIAL_CHRISTOFFEL_PLUS_THE_FULL_PHYSICALLY_RAISED_VARIABLE_CONTORSION_M99
import TOD2_NORM_ORIGINAL_DUAL_BASIS_TRACE_R2
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry Set Filter Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_true_horizontal_basis_projecting_to_the_native_axes_and_its_physical_unit_normal_split_every_vector_using_only_the_inverse_of_the_actual_spatial_Gram
    (G:Cov2) (z:E) (M:MetricConnectionAt G z) (n:E) (e:Ix3→E) (h:SpinRealMatrix)
    (π:E→L[ℝ]SpaceModel) (axes:∀i,π (e i)=endUnitAxis i)
    (nn:chartB G z n n= -1) (orth:∀i,chartB G z n (e i)=0)
    (gram:∀i j,chartB G z (e i) (e j)=h i j) (hu:IsUnit h.det) (w:E):
    w=(∑i:Ix3,(∑j:Ix3,h⁻¹ i j*chartB G z w (e j)) • e i)+(-chartB G z w n) • n:=by
  let L:SpaceModel→L[ℝ]E:=∑i:Ix3,(PiLp.proj 2 (fun _:Ix3=>ℝ) i).smulRight (e i)
  have read(v:SpaceModel):L v=∑i:Ix3,v i • e i:=by
    simp only [L,_root_.sum_apply,ContinuousLinearMap.smulRight_apply]
    rfl
  have back(v:SpaceModel):π (L v)=v:=by
    rw [read,map_sum];simp only [map_smul,axes,sum_smul_endUnitAxis]
  have inj:Function.Injective L:=by
    intro a b eq
    simpa only [back] using congrArg π eq
  have o(v:SpaceModel):chartB G z n (L v)=0:=by
    rw [read,map_sum];simp only [map_smul,orth,smul_zero,Finset.sum_const_zero]
  obtain ⟨s,v,hv⟩:=norm_original_normal_tangent_span (chartB G z) n L nn o inj w
  have time:-chartB G z w n=s:=by rw [M.symm w n,hv,map_add,map_smul,smul_eq_mul,nn,o,mul_neg_one,add_zero,neg_neg]
  have row(i:Ix3):chartB G z w (e i)=(h *ᵥ (fun j=>v j)) i:=by
    rw [M.symm w (e i),hv,map_add,map_smul,smul_eq_mul,M.symm (e i) n,orth,mul_zero,zero_add,read,map_sum]
    simp only [map_smul,smul_eq_mul,gram]
    change (∑j:Ix3,v j*h i j)=∑j:Ix3,h i j*v j
    apply Finset.sum_congr rfl
    intro j _
    ring
  have upper:h⁻¹ *ᵥ (fun i=>chartB G z w (e i))=fun i=>v i:=by
    simp_rw [row]
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  have comp(i:Ix3):(∑j:Ix3,h⁻¹ i j*chartB G z w (e j))=v i:=congrFun upper i
  rw [time];simp_rw [comp];rw [←read,add_comm,hv]

theorem kn_actual_the_native_moving_horizontal_Gauss_splitting_uses_only_the_original_connection_and_returns_its_normal_row_from_the_same_real_orthogonality_jet
    (Ω:Set E) (O:IsOpen Ω) (G:Cov2) (e:Ix3→E→E) (n:E→E)
    (π:E→L[ℝ]SpaceModel) (h:SpatialCov2) (z:E) (hz:z∈Ω) (M:MetricConnectionAt G z)
    (D:∀i,DifferentiableAt ℝ (e i) z) (dn:DifferentiableAt ℝ n z)
    (axes:∀i,π (e i z)=endUnitAxis i) (nn:chartB G z (n z) (n z)= -1)
    (orth:∀p∈Ω,∀i,chartB G p (n p) (e i p)=0)
    (met:∀i j,chartB G z (e i z) (e j z)=h (π z) i j) (hu:IsUnit (h (π z)).det)
    (i j:Ix3):
    let W:=normChartNabla G (e j) z (e i z)
    let A:=chartB G z (normChartNabla G n z (e i z)) (e j z)
    W=(∑k:Ix3,knActualPhysicalRaisedHorizontalConnection G e h π i j k z • e k z)+A • n z:=by
  intro W A
  have f:=kn_actual_a_true_horizontal_basis_projecting_to_the_native_axes_and_its_physical_unit_normal_split_every_vector_using_only_the_inverse_of_the_actual_spatial_Gram G z M (n z) (fun a=>e a z) (h (π z)) π axes nn (orth z hz) met hu W
  have c:(fun u=>chartB G u (n u) (e j u))=ᶠ[𝓝 z](fun _=>0):=by
    filter_upwards [O.mem_nhds hz] with u hu
    exact orth u hu j
  have dif:=trueAmbientMetric_pairDiff G z (e i z) M n (e j) dn (D j)
  have zeroD:fderiv ℝ (fun _:E=>(0:ℝ)) z=0:=(hasFDerivAt_const (0:ℝ) z).fderiv
  rw [c.fderiv_eq,zeroD,_root_.zero_apply] at dif
  change 0=A+chartB G z (n z) W at dif
  rw [M.symm (n z) W] at dif
  have t:-chartB G z W (n z)=A:=by linarith only [dif]
  change W=(∑ k:Ix3,(∑l:Ix3,(h (π z))⁻¹ k l*chartB G z W (e l z)) • e k z)+A • n z
  rw [t] at f
  exact f

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_horizontal_basis_projecting_to_the_native_axes_and_its_physical_unit_normal_split_every_vector_using_only_the_inverse_of_the_actual_spatial_Gram
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_moving_horizontal_Gauss_splitting_uses_only_the_original_connection_and_returns_its_normal_row_from_the_same_real_orthogonality_jet
