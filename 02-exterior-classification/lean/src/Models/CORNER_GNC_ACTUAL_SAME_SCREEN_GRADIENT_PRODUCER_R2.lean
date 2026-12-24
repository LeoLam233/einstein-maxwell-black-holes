import TOD2_CORNER_GNC_ACTUAL_COMPLETED_AXIS_BILINEAR_READ

/-! Solving the exact two-label Riesz problem in the original
positive screen produces the smooth grad c in the overlap formula.
Neither the gradient nor its smoothness is an extra premise. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualScreenTwoDet (Γ:Fin 2→Fin 2→ℝ) : ℝ :=
  Γ 0 0*Γ 1 1-Γ 0 1*Γ 0 1

def gncActualScreenTwoGradient (Γ:Fin 2→Fin 2→ℝ) (d:Y) : Y :=
  ![(Γ 1 1*d 0-Γ 0 1*d 1)/gncActualScreenTwoDet Γ,
    (Γ 0 0*d 1-Γ 0 1*d 0)/gncActualScreenTwoDet Γ]

theorem gnc_actual_same_positive_screen_two_determinant_pos
    (Γ:Fin 2→Fin 2→ℝ) (symm:Γ 1 0=Γ 0 1)
    (P:∀z:Y,z≠0→0<gncActualAxisAngularBilinear Γ z z) :
    0<gncActualScreenTwoDet Γ := by
  let u:Y:=![1,0]
  have u0:u≠0 := by intro H;have T:=congrFun H 0;change (1:ℝ)=0 at T;norm_num at T
  have A:0<Γ 0 0 := by
    simpa [gnc_actual_axis_angular_bilinear_all_slots,Fin.sum_univ_two,u] using P u u0
  let v:Y:=![-Γ 0 1,Γ 0 0]
  have v0:v≠0 := by
    intro H
    have T:=congrFun H 1
    change Γ 0 0=0 at T
    exact A.ne' T
  have H : gncActualAxisAngularBilinear Γ v v=Γ 0 0*gncActualScreenTwoDet Γ := by
    rw [gnc_actual_axis_angular_bilinear_all_slots]
    simp [Fin.sum_univ_two,v,symm,gncActualScreenTwoDet]
    ring
  have B := P v v0
  rw [H] at B
  exact pos_of_mul_pos_right B A.le

theorem gnc_actual_same_physical_screen_gradient_reads_exact_dc
    (Γ:Fin 2→Fin 2→ℝ) (dc:Y→L[ℝ]ℝ)
    (symm:Γ 1 0=Γ 0 1) (P:∀z:Y,z≠0→0<gncActualAxisAngularBilinear Γ z z) :
    let e:Fin 2→Y:=fun i j=>if j=i then 1 else 0
    let d:=fun i=>dc (e i)
    let w:=gncActualScreenTwoGradient Γ d
    ∀z:Y,gncActualAxisAngularBilinear Γ w z=dc z := by
  intro e d w z
  have dz : z=z 0 • e 0+z 1 • e 1 := by
    funext i
    fin_cases i <;> simp [e,Pi.smul_apply,smul_eq_mul]
  have zD : dc z=z 0*d 0+z 1*d 1 := by
    conv_lhs => rw [dz]
    simp [d,smul_eq_mul]
  rw [gnc_actual_axis_angular_bilinear_all_slots,zD,Fin.sum_univ_two]
  simp only [Fin.sum_univ_two,symm]
  let Δ:=gncActualScreenTwoDet Γ
  have A : 0<Δ:=gnc_actual_same_positive_screen_two_determinant_pos Γ symm P
  change Γ 0 0*((Γ 1 1*d 0-Γ 0 1*d 1)/Δ)*z 0+
    Γ 0 1*((Γ 1 1*d 0-Γ 0 1*d 1)/Δ)*z 1+
    (Γ 0 1*((Γ 0 0*d 1-Γ 0 1*d 0)/Δ)*z 0+
      Γ 1 1*((Γ 0 0*d 1-Γ 0 1*d 0)/Δ)*z 1)=_
  field_simp [A.ne']
  unfold Δ gncActualScreenTwoDet
  ring

theorem gnc_actual_real_label_screen_gradient_is_smooth_in_same_value_and_jet
    (Γ:Fin 2→Fin 2→E→ℝ) (d:Fin 2→E→ℝ) (x:E)
    (G:∀i j,ContDiffAt ℝ ∞ (Γ i j) x)
    (D:∀i,ContDiffAt ℝ ∞ (d i) x)
    (P:gncActualScreenTwoDet (fun i j=>Γ i j x)≠0) :
    ∀i,ContDiffAt ℝ ∞ (fun z=>gncActualScreenTwoGradient (fun j k=>Γ j k z) (fun j=>d j z) i) x := by
  let Δ:=fun z:E=>gncActualScreenTwoDet (fun i j=>Γ i j z)
  have A : ContDiffAt ℝ ∞ Δ x := ((G 0 0).mul (G 1 1)).sub ((G 0 1).mul (G 0 1))
  have d0 : Δ x≠0:=P
  intro i
  fin_cases i
  · exact (((G 1 1).mul (D 0)).sub ((G 0 1).mul (D 1))).div A d0
  · exact (((G 0 0).mul (D 1)).sub ((G 0 1).mul (D 0))).div A d0

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_positive_screen_two_determinant_pos
#print axioms EMClassification.WedgeEdge.gnc_actual_same_physical_screen_gradient_reads_exact_dc
#print axioms EMClassification.WedgeEdge.gnc_actual_real_label_screen_gradient_is_smooth_in_same_value_and_jet
