import TOD2_FORWARD_KN_ACTUAL_THE_ANGULAR_KILLING_EQUATION_MAKES_ITS_TRUE_AREA_CONTRACTION_CLOSED_IN_EVERY_REGULAR_HORIZON_COORDINATE_ROOM_M45
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The two plane components of the actual area contraction suffice:
construct its potential in either stereographic plane and read a zero of
the genuine two-component Killing field at every interior extremum. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

def knActualAngularAreaRow (a b:ℝ):A₂→L[ℝ]ℝ:=
  a • PiLp.proj 2 (fun _:Fin 2=>ℝ) 0 + b • PiLp.proj 2 (fun _:Fin 2=>ℝ) 1

theorem kn_actual_native_angular_area_row_on_each_coordinate_axis (a b:ℝ):
    knActualAngularAreaRow a b (knActualAngularAxis 0)=a ∧
    knActualAngularAreaRow a b (knActualAngularAxis 1)=b:=by
  have entry (i j:Fin 2):
      (show A₂→L[ℝ]ℝ from PiLp.proj 2 (fun _:Fin 2=>ℝ) i) (knActualAngularAxis j)=
        if j=i then (1:ℝ) else 0:=rfl
  simp [knActualAngularAreaRow,add_apply,smul_apply,entry]

theorem kn_actual_two_dimensional_axis_curl_constructs_a_genuine_potential_on_the_native_angular_room
    (a b:A₂→ℝ) (U:Set A₂) (op:IsOpen U) (cv:Convex ℝ U)
    (ad:DifferentiableOn ℝ a U) (bd:DifferentiableOn ℝ b U)
    (closed:∀x∈U,knActualAngularPartial b x 0=knActualAngularPartial a x 1):
    ∃F:A₂→ℝ,∀x∈U,HasFDerivAt F (knActualAngularAreaRow (a x) (b x)) x:=by
  let A:=fun x=>knActualAngularAreaRow (a x) (b x)
  have DA:DifferentiableOn ℝ A U:=(ad.smul_const _).add (bd.smul_const _)
  apply cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op DA
  intro x hx u v
  let C:=fderiv ℝ A x
  have dA:DifferentiableAt ℝ A x:=(DA x hx).differentiableAt (op.mem_nhds hx)
  have pd (i j:Fin 2):
      knActualAngularPartial (fun y=>A y (knActualAngularAxis j)) x i=
        C (knActualAngularAxis i) (knActualAngularAxis j):=
    congrArg (fun L:A₂→L[ℝ]ℝ=>L (knActualAngularAxis i))
      ((ContinuousLinearMap.apply ℝ ℝ (knActualAngularAxis j)).hasFDerivAt.comp x dA.hasFDerivAt).fderiv
  have e0:(fun y=>A y (knActualAngularAxis 0))=a:=funext (fun y=>
    (kn_actual_native_angular_area_row_on_each_coordinate_axis (a y) (b y)).1)
  have e1:(fun y=>A y (knActualAngularAxis 1))=b:=funext (fun y=>
    (kn_actual_native_angular_area_row_on_each_coordinate_axis (a y) (b y)).2)
  have sym:C (knActualAngularAxis 0) (knActualAngularAxis 1)=C (knActualAngularAxis 1) (knActualAngularAxis 0):=by
    rw [←pd 0 1,←pd 1 0,e1,e0]
    exact closed x hx
  have split (w:A₂):w=w 0 • knActualAngularAxis 0+w 1 • knActualAngularAxis 1:=by
    ext j
    fin_cases j <;> simp [knActualAngularAxis,PiLp.add_apply,PiLp.smul_apply]
  have dec (w z:A₂):
      C w z=w 0*(z 0*C (knActualAngularAxis 0) (knActualAngularAxis 0)+z 1*C (knActualAngularAxis 0) (knActualAngularAxis 1))+
        w 1*(z 0*C (knActualAngularAxis 1) (knActualAngularAxis 0)+z 1*C (knActualAngularAxis 1) (knActualAngularAxis 1)):=by
    conv_lhs => rw [split w, split z]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  change C u v=C v u
  rw [dec u v,dec v u,sym]
  ring

theorem kn_actual_a_true_extremum_of_the_native_angular_area_primitive_annihilates_both_components_of_the_actual_Killing_field
    (F:A₂→ℝ) (x:A₂) (ρ u v:ℝ) (pos:0<ρ)
    (D:HasFDerivAt F (knActualAngularAreaRow (-(ρ*v)) (ρ*u)) x) (mx:IsLocalMax F x):
    u=0 ∧ v=0:=by
  have row:knActualAngularAreaRow (-(ρ*v)) (ρ*u)=0:=D.fderiv.symm.trans mx.fderiv_eq_zero
  have ax:=kn_actual_native_angular_area_row_on_each_coordinate_axis (-(ρ*v)) (ρ*u)
  rw [row] at ax
  have eu:ρ*u=0:=ax.2.symm
  have ne: -(ρ*v)=0:=ax.1.symm
  have ev:ρ*v=0:=neg_eq_zero.mp ne
  exact ⟨(mul_eq_zero.mp eu).resolve_left pos.ne',(mul_eq_zero.mp ev).resolve_left pos.ne'⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_dimensional_axis_curl_constructs_a_genuine_potential_on_the_native_angular_room
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_extremum_of_the_native_angular_area_primitive_annihilates_both_components_of_the_actual_Killing_field
