import TOD2_CORNER_GNC_ACTUAL_COMPLETED_METRIC_AFFINE_B_RAYS_R3

/-! On the true completed B=0 sheet the A-coordinate affine rays are
also null and geodesic. The proof uses g_AA=B²·f/4 and g_iA=B·h_i/2
as actual smooth identities: a single vanishing of g_AA would not be
enough for retaining the Levi-Civita equation through the boundary. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_corner_metric_A_slot_values
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (x:SpaceTimeModel) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    G x 0 0=(x 1)^2*gncActualCompletedCornerCoefficient κ P f x/4 ∧
      G x 2 0=x 1/2*gncActualCompletedCornerCoefficient κ P (h 0) x ∧
      G x 3 0=x 1/2*gncActualCompletedCornerCoefficient κ P (h 1) x := by
  simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,
    gncActualCornerReadVelocity,gncQuadrantMetricValue,eAxis,Fin.sum_univ_two,axisRead]

theorem gnc_actual_corner_metric_A_axis_christoffel_zero
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (Z:z 1=0)
    (F:DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P f) z)
    (H:∀i,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P (h i)) z) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    G z 0 0=0 ∧ ∀a:Ix4,christoffel G z a 0 0=0 := by
  intro G
  let b := axisRead (1:Ix4)
  have bz:b z=0 := Z
  have V₀ : (fun x=>G x 0 0)=(fun x=>b x^2*gncActualCompletedCornerCoefficient κ P f x/4) :=
    funext (fun x=>(gnc_actual_corner_metric_A_slot_values κ P f h γ x).1)
  have V₁ : (fun x=>G x 1 0)=(fun _ : SpaceTimeModel=>(1:ℝ)/2) :=
    funext (fun x=>by simpa only [ite_true] using (gnc_actual_corner_metric_B_row_is_constant κ P f h γ x 0).1)
  have V₂ : (fun x=>G x 2 0)=(fun x=>b x/2*gncActualCompletedCornerCoefficient κ P (h 0) x) :=
    funext (fun x=>(gnc_actual_corner_metric_A_slot_values κ P f h γ x).2.1)
  have V₃ : (fun x=>G x 3 0)=(fun x=>b x/2*gncActualCompletedCornerCoefficient κ P (h 1) x) :=
    funext (fun x=>(gnc_actual_corner_metric_A_slot_values κ P f h γ x).2.2)
  have V (j:Ix4) : chartPartial (fun x=>G x 0 0) z j=0 := by
    rw [V₀]
    have D := (((b.hasFDerivAt (x:=z)).pow 2).mul F.hasFDerivAt).mul
      (hasFDerivAt_const (c:=(4:ℝ)⁻¹) z)
    change HasFDerivAt (fun x=>b x^2*gncActualCompletedCornerCoefficient κ P f x*(4:ℝ)⁻¹) _ z at D
    simp only [div_eq_mul_inv]
    unfold chartPartial
    rw [D.fderiv]
    simp [bz]
  have Q (i:Fin 2) : chartPartial
      (fun x=>b x/2*gncActualCompletedCornerCoefficient κ P (h i) x) z 0=0 := by
    have D := ((b.hasFDerivAt (x:=z)).mul
      (hasFDerivAt_const (c:=(2:ℝ)⁻¹) z)).mul (H i).hasFDerivAt
    change HasFDerivAt (fun x=>b x*(2:ℝ)⁻¹*gncActualCompletedCornerCoefficient κ P (h i) x) _ z at D
    simp only [div_eq_mul_inv]
    unfold chartPartial
    rw [D.fderiv]
    have ba : b (eAxis 0)=0 := by simp [b,axisRead,eAxis]
    simp [bz,ba]
  have E : chartPartial (fun _ : SpaceTimeModel=>(1:ℝ)/2) z 0=0 := by
    unfold chartPartial
    have D : HasFDerivAt (fun _:SpaceTimeModel=>(1:ℝ)/2) (0:SpaceTimeModel→L[ℝ]ℝ) z :=
      hasFDerivAt_const (c:=(1:ℝ)/2) z
    rw [D.fderiv,zero_apply]
  have U (j:Ix4) : chartPartial (fun x=>G x j 0) z 0=0 := by
    fin_cases j
    · exact V 0
    · change chartPartial (fun x=>G x 1 0) z 0=0
      rw [V₁]; exact E
    · change chartPartial (fun x=>G x 2 0) z 0=0
      rw [V₂];exact Q 0
    · change chartPartial (fun x=>G x 3 0) z 0=0
      rw [V₃];exact Q 1
  refine ⟨?_,?_⟩
  · exact (congrFun V₀ z).trans (by simp [bz])
  · intro a
    unfold christoffel
    simp [V,U]

theorem gnc_actual_corner_metric_A_axis_ray_same_true_spray
    (κ P:ℝ) (f:SpaceTimeModel→ℝ) (h:Fin 2→SpaceTimeModel→ℝ)
    (γ:Fin 2→Fin 2→SpaceTimeModel→ℝ) (z:SpaceTimeModel) (A:ℝ) (O:Set SpaceTimeModel)
    (Z:z 1=0) (room:∀t∈Icc (0:ℝ) 1,z+t • (A • eAxis 0)∈O)
    (F:∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P f) y)
    (H:∀i,∀y∈O,DifferentiableAt ℝ (gncActualCompletedCornerCoefficient κ P (h i)) y) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let c:=fun t:ℝ=>(z+t • (A • eAxis 0),A • eAxis 0)
    TrueGeodesicArc G O c (Icc 0 1) ∧
      ∀t∈Icc (0:ℝ) 1,chartB G (c t).1 (c t).2 (c t).2=0 := by
  intro G c
  have cross (t:ℝ) : (c t).1 1=0 := by
    change (z+t • (A • eAxis 0)) 1=0
    simp [eAxis,Z]
  have K (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :=
    gnc_actual_corner_metric_A_axis_christoffel_zero κ P f h γ (c t).1 (cross t)
      (F _ (room t ht)) (fun i=>H i _ (room t ht))
  have KG (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : chartGamma G (c t).1 (eAxis 0) (eAxis 0)=0 := by
    apply PiLp.ext
    intro i
    rw [chartGamma_coord]
    have T := (K t ht).2
    change ∑j,∑k,christoffel G (c t).1 i j k * (eAxis (0:Ix4)) j * (eAxis (0:Ix4)) k = _
    simpa [Fin.sum_univ_four,eAxis] using T i
  refine ⟨?_,?_⟩
  · intro t T
    refine ⟨room t T,?_⟩
    have E : geodesicField G (c t)=(A • eAxis 0,(0:SpaceTimeModel)) := by
      apply Prod.ext
      · rfl
      · rw [chartGamma_geodesic]
        change -chartGamma G (c t).1 (A • eAxis 0) (A • eAxis 0)=0
        simp only [map_smul,smul_apply,KG t T,smul_zero,neg_zero]
    rw [E]
    have C := (((hasDerivAt_id t).smul_const (A • eAxis 0)).const_add z).prodMk
      (hasDerivAt_const t (A • eAxis (0:Ix4)))
    simpa only [id_eq,one_smul] using C
  · intro t T
    change chartB G (c t).1 (A • eAxis 0) (A • eAxis 0)=0
    have W := (K t T).1
    change G (c t).1 0 0=0 at W
    simp only [map_smul,smul_apply,chartB_axes,W,smul_zero]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_A_slot_values
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_A_axis_christoffel_zero
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_metric_A_axis_ray_same_true_spray

