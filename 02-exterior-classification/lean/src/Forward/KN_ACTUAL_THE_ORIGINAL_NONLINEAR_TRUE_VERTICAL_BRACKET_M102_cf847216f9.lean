import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_MOVING_HORIZONTAL_VECTORS_AND_THEIR_OWN_UNIT_NORMAL_DECOMPOSE_EVERY_ACTUAL_AMBIENT_VECTOR_IN_THE_NONORTHONORMA_H9874412BEF_M101
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_PROJECTED_LEVI_CIVITA_IN_A_NONLINEAR_NORMAL_QUOTIENT_ROOM_IS_THE_PULLED_VARIABLE_SPATIAL_CHRISTOFFEL_PLUS_THE__HF42585D641_M99
open Set Filter Function
open scoped Topology ContDiff Matrix BigOperators
namespace EMClassification.Tod3.Recovery
open Tod4 PairedGeometry SpinClifford
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "E" => SpaceTimeModel

def knActualNonlinearAmbientNormalShapeRow (G:Cov2) (e:Ix3→E→E) (n:E→E) (i j:Ix3) (z:E):ℝ:=
  -chartB G z (n z) (normChartNabla G (e j) z (e i z))

theorem kn_actual_the_nonlinear_normal_quotient_frame_of_a_true_original_horizontal_section_owns_its_full_Gauss_splitting_and_the_actual_differential_and_antisymmetric_part_of_its_normal_shape_from_the_same_metric_orthogonality_and_vertical_bracket
    (Ω:Set E) (o:IsOpen Ω) (G:Cov2) (e:Ix3→E→E) (n Y:E→E) (σ:E→SpaceModel) (h:SpatialCov2)
    (M:∀z∈Ω,MetricConnectionAt G z)
    (sm:∀z∈Ω,∀i,ContDiffAt ℝ (1+1) (e i) z) (sn:∀z∈Ω,DifferentiableAt ℝ n z)
    (ax:∀z∈Ω,∀i,fderiv ℝ σ z (e i z)=endUnitAxis i)
    (unit:∀z∈Ω,chartB G z (n z) (n z)= -1)
    (perp:∀z∈Ω,∀i,chartB G z (n z) (e i z)=0)
    (gram:∀z∈Ω,∀i j,chartB G z (e i z) (e j z)=h (σ z) i j)
    (hu:∀z∈Ω,IsUnit (h (σ z)).det):
    let P:=knActualNonlinearPhysicalRaisedHorizontalConnection G e h σ
    let A:=knActualNonlinearAmbientNormalShapeRow G e n
    (∀z∈Ω,∀i j,normChartNabla G (e j) z (e i z)=(∑k:Ix3,P i j k z • e k z)+A i j z • n z) ∧
    (∀z∈Ω,∀i j,chartB G z (normChartNabla G n z (e i z)) (e j z)=A i j z ∧ DifferentiableAt ℝ (A i j) z) ∧
    ∀z∈Ω,∀(N:ℝ) (Q:SpinRealMatrix),chartB G z (n z) (Y z)= -N →
      (∀i j,chartTrueFieldBracket (e i) (e j) z=Q i j • Y z) →
      let K:=fun i j:Ix3=>(A i j z+A j i z)/2
      (∀i j,K i j=K j i) ∧ ∀i j,A i j z=K i j+(N/2)*Q i j:=by
  intro P A
  have norm(i j:Ix3) (z:E) (hz:z∈Ω):chartB G z (normChartNabla G n z (e i z)) (e j z)=A i j z:=by
    have same:(fun w=>chartB G w (n w) (e j w))=ᶠ[𝓝 z](fun _=>0):=by
      filter_upwards [o.mem_nhds hz] with w hw
      exact perp w hw j
    have der:=trueAmbientMetric_pairDiff G z (e i z) (M z hz) n (e j) (sn z hz) ((sm z hz j).differentiableAt (by decide))
    have zeroD:fderiv ℝ (fun _:E=>(0:ℝ)) z=0:=(hasFDerivAt_const (0:ℝ) z).fderiv
    rw [same.fderiv_eq,zeroD,_root_.zero_apply] at der
    change _= -chartB G z (n z) (normChartNabla G (e j) z (e i z))
    linarith only [der]
  refine ⟨?_,?_,?_⟩
  · intro z hz i j
    let W:=normChartNabla G (e j) z (e i z)
    have spl:=kn_actual_a_true_horizontal_basis_projecting_to_the_native_axes_and_its_physical_unit_normal_split_every_vector_using_only_the_inverse_of_the_actual_spatial_Gram G z (M z hz) (n z) (fun a=>e a z) (h (σ z)) (fderiv ℝ σ z) (ax z hz) (unit z hz) (perp z hz) (gram z hz) (hu z hz) W
    change W=(∑k:Ix3,(∑j:Ix3,(h (σ z))⁻¹ k j*chartB G z W (e j z)) • e k z)+(-chartB G z (n z) W) • n z
    rw [(M z hz).symm (n z) W]
    exact spl
  · intro z hz i j
    refine ⟨norm i j z hz,?_⟩
    have di: DifferentiableAt ℝ (e i) z:=(sm z hz i).differentiableAt (by decide)
    have dj:DifferentiableAt ℝ (e j) z:=(sm z hz j).differentiableAt (by decide)
    have jac:DifferentiableAt ℝ (fderiv ℝ (e j)) z:=
      ((sm z hz j).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    have save:DifferentiableAt ℝ (fun y=>normChartNabla G (e j) y (e i y)) z:=
      (jac.clm_apply di).add (((M z hz).Γ.clm_apply di).clm_apply dj)
    exact ((((M z hz).B.differentiableAt (by decide)).clm_apply (sn z hz)).clm_apply save).neg
  · intro z hz N Q ny br K
    refine ⟨fun i j=>by change (A i j z+A j i z)/2=(A j i z+A i j z)/2;ring,?_⟩
    intro i j
    have t:=congrArg (chartB G z (n z)) (trueAmbientTorsion_reads_fieldBracket G z (M z hz) (e i) (e j))
    rw [br,map_smul,smul_eq_mul,ny,map_sub] at t
    change -(chartB G z (n z) (normChartNabla G (e j) z (e i z)))=
      (-(chartB G z (n z) (normChartNabla G (e j) z (e i z)))-(chartB G z (n z) (normChartNabla G (e i) z (e j z))))/2+(N/2)*Q i j
    linarith only [t]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_nonlinear_normal_quotient_frame_of_a_true_original_horizontal_section_owns_its_full_Gauss_splitting_and_the_actual_differential_and_antisymmetric_part_of_its_normal_shape_from_the_same_metric_orthogonality_and_vertical_bracket
