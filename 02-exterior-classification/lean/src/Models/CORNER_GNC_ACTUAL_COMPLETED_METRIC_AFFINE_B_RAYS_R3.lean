import TOD2_CORNER_GNC_ACTUAL_COMPLETED_PHYSICAL_METRIC_R9
import GEODESIC_ACTUAL_CHART_CONNECTION
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

/-! The true B-coordinate arcs of the same completed metric are
affine null geodesics on the full collar. This is the transverse
family used by the exact future-frame transition. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualCornerReadVelocity (v:SpaceTimeModel) : GNCVector (Fin 2→ℝ) :=
  ((v 0,v 1),fun i=>if i=0 then v 2 else v 3)

def gncActualCompletedMetricMatrix (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) : Cov2 :=
  fun z i j=>gncActualCompletedMetricValue κ P f h γ z
    (gncActualCornerReadVelocity (eAxis i)) (gncActualCornerReadVelocity (eAxis j))

theorem gnc_actual_corner_metric_B_row_is_constant
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (j:Ix4) :
    gncActualCompletedMetricMatrix κ P f h γ z 1 j=(if j=0 then (1:ℝ)/2 else 0) ∧
    gncActualCompletedMetricMatrix κ P f h γ z j 1=(if j=0 then (1:ℝ)/2 else 0) := by
  fin_cases j <;> simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,
    gncActualCornerReadVelocity,gncQuadrantMetricValue,eAxis]

theorem gnc_actual_corner_metric_B_coordinate_is_affine_null
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    G z 1 1=0 ∧ ∀a:Ix4,christoffel G z a 1 1=0 := by
  intro G
  have L (i:Ix4) : (fun z=>G z 1 i)=(fun _ : SpaceTimeModel=>if i=0 then (1:ℝ)/2 else 0) :=
    funext (fun z=>(gnc_actual_corner_metric_B_row_is_constant κ P f h γ z i).1)
  have R (i:Ix4) : (fun z=>G z i 1)=(fun _ : SpaceTimeModel=>if i=0 then (1:ℝ)/2 else 0) :=
    funext (fun z=>(gnc_actual_corner_metric_B_row_is_constant κ P f h γ z i).2)
  have E (c:ℝ) (i:Ix4) : chartPartial (fun _:SpaceTimeModel=>c) z i=0 := by
    unfold chartPartial
    have D : HasFDerivAt (fun _:SpaceTimeModel=>c) (0:SpaceTimeModel→L[ℝ]ℝ) z :=
      hasFDerivAt_const (c:=c) z
    rw [D.fderiv,zero_apply]
  refine ⟨?_,?_⟩
  · have Z := (gnc_actual_corner_metric_B_row_is_constant κ P f h γ z 1).1
    simpa using Z
  · intro a
    unfold christoffel
    have T (b:Ix4) :
      (chartPartial (fun z=>G z b 1) z 1+chartPartial (fun z=>G z b 1) z 1-
        chartPartial (fun z=>G z 1 1) z b)=0 := by
      rw [R b,L 1]
      simp only [E,zero_add,sub_zero]
    simp [T]

theorem gnc_actual_corner_metric_B_ray_same_true_spray
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (B:ℝ) (O:Set SpaceTimeModel)
    (room:∀t∈Icc (0:ℝ) 1,z+t • (B • eAxis 1)∈O) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let c:=fun t:ℝ=>(z+t • (B • eAxis 1),B • eAxis 1)
    TrueGeodesicArc G O c (Icc 0 1) ∧ ∀t:ℝ,chartB G (c t).1 (c t).2 (c t).2=0 := by
  intro G c
  have Z (y:SpaceTimeModel) : chartGamma G y (eAxis 1) (eAxis 1)=0 := by
    apply PiLp.ext
    intro i
    rw [chartGamma_coord]
    have T := (gnc_actual_corner_metric_B_coordinate_is_affine_null κ P f h γ y).2
    change ∑j,∑k,christoffel G y i j k * (eAxis (1:Ix4)) j * (eAxis (1:Ix4)) k = _
    simpa [Fin.sum_univ_four,eAxis] using T i
  refine ⟨?_,?_⟩
  · intro t T
    refine ⟨room t T,?_⟩
    have E : geodesicField G (c t)=(B • eAxis 1,(0:SpaceTimeModel)) := by
      apply Prod.ext
      · rfl
      · rw [chartGamma_geodesic]
        change -chartGamma G (c t).1 (B • eAxis 1) (B • eAxis 1)=0
        simp only [map_smul,smul_apply,Z,smul_zero,neg_zero]
    rw [E]
    have C := (((hasDerivAt_id t).smul_const (B • eAxis 1)).const_add z).prodMk
      (hasDerivAt_const t (B • eAxis (1:Ix4)))
    simpa only [id_eq,one_smul] using C
  · intro t
    change chartB G (c t).1 (B • eAxis 1) (B • eAxis 1)=0
    have Z := (gnc_actual_corner_metric_B_coordinate_is_affine_null κ P f h γ (c t).1).1
    change G (c t).1 1 1=0 at Z
    simp only [map_smul,smul_apply,chartB_axes,Z,smul_zero]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_B_row_is_constant
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_B_coordinate_is_affine_null
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_B_ray_same_true_spray
