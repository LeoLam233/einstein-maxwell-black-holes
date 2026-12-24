import TOD4_GRAPH_ACTUAL_OUTER_ZERO_SECTION_REAL_SHIFT_FORCE_R3
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel

/-- The fifteen real inverse slots control the original stationary
pressure and the full spatial symbol. The comparison is with the
flat *coefficients*, not a replacement physical metric or graph. -/
theorem c30rTod5_the_measured_stationary_inverse_of_a_nearly_flat_native_matrix_controls_pressure_and_its_spatial_quadratic
    (G:Cov2)(z:E)(p:V)(δ:ℝ)(δ0:0≤δ)
    (A:|((G z)⁻¹) 0 0+1|≤δ)
    (B:∀i:Ix3,|((G z)⁻¹) 0 i.succ|≤δ)
    (C:∀i j:Ix3,|((G z)⁻¹) i.succ j.succ-(if i=j then 1 else 0)|≤δ):
    let P:=stationaryGraphPressure G (fun _ i=>p i) z
    let N:=∑i:Ix3,∑j:Ix3,((G z)⁻¹) i.succ j.succ*p i*p j
    |P-(1-‖p‖^2)|≤δ*(1+6*‖p‖+9*‖p‖^2) ∧ (1-9*δ)*‖p‖^2≤N:=by
  intro P N
  let Q:=(G z)⁻¹
  let s:=∑i:Ix3,Q 0 i.succ*p i
  let F:=fun (i j:Ix3)=>Q i.succ j.succ-(if i=j then (1:ℝ) else 0)
  have h(i:Ix3):|p i|≤‖p‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  have sB:|s|≤3*(δ*‖p‖):=by
    calc
      _≤∑i:Ix3,|Q 0 i.succ*p i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i:Ix3,δ*‖p‖:=Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_mul (B i) (h i) (abs_nonneg _) δ0)
      _=_:=by simp
  have term(i j:Ix3):|F i j*p i*p j|≤δ*‖p‖*‖p‖:=by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (C i j) (h i) (abs_nonneg _) δ0) (h j) (abs_nonneg _) (mul_nonneg δ0 (norm_nonneg _))
  have e:N-‖p‖^2=∑i:Ix3,∑j:Ix3,F i j*p i*p j:=by
    have N₀:‖p‖^2=∑i:Ix3,∑j:Ix3,(if i=j then (1:ℝ) else 0)*p i*p j:=by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pow_two]
    rw [N₀]
    unfold N
    simp only [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold F Q
    ring
  have nB:|N-‖p‖^2|≤9*δ*‖p‖^2:=by
    rw [e]
    calc
      _≤∑i:Ix3,|∑j:Ix3,F i j*p i*p j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i:Ix3,∑j:Ix3,|F i j*p i*p j|:=
        Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
      _≤∑i:Ix3,∑j:Ix3,δ*‖p‖*‖p‖:=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>term i j))
      _=_:=by simp <;> ring
  have eq:P-(1-‖p‖^2)= -(Q 0 0+1)+2*s-(N-‖p‖^2):=by
    unfold P N s Q stationaryGraphPressure
    ring
  have d:|P-(1-‖p‖^2)|≤δ*(1+6*‖p‖+9*‖p‖^2):=by
    rw [eq]
    calc
      _≤|-(Q 0 0+1)+2*s|+|N-‖p‖^2|:=abs_sub _ _
      _≤(|-(Q 0 0+1)|+|2*s|)+|N-‖p‖^2|:=add_le_add (abs_add_le _ _) le_rfl
      _≤_:=by
        rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤(2:ℝ))]
        calc
          _≤δ+2*(3*(δ*‖p‖))+9*δ*‖p‖^2:=
            add_le_add (add_le_add A (mul_le_mul_of_nonneg_left sB (by norm_num))) nB
          _=_:=by ring
  refine ⟨d,?_⟩
  have h:= (abs_le.mp nB).1
  nlinarith only [h]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_measured_stationary_inverse_of_a_nearly_flat_native_matrix_controls_pressure_and_its_spatial_quadratic
