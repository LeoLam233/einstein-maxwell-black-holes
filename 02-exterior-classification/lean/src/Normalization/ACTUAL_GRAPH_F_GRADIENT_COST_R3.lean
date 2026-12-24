import TOD2_NORM_ACTUAL_PHYSICAL_TRANSVERSE_COORDS_R3
import TOD2_NORM_ACTUAL_SAME_PLANE_F_POWER_R2

/-! Price the actual lifted f and f_w in the genuine
physical variables. ∂_x on the graph differs from the
original Cartesian ∂_x exactly by ∂_x v times the same f_w. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2600000
local notation "E" => SpaceModel
local notation "X" => NormPlane

theorem norm_actual_physical_graph_f_derivative_reads_same_f
    (f : E→ℝ) (Z : ℝ) (v : X→ℝ) (x u : X)
    (dv : DifferentiableAt ℝ v x)
    (df : DifferentiableAt ℝ f (normOriginalPlanarPhysicalPoint x (Z+v x))) :
    let p := normOriginalPlanarPhysicalPoint x (Z+v x)
    let J := normPhysicalUnscaledTransverseCollar Z v
    fderiv ℝ (fun w:ℝ=>f (J (w,x))) 0 1=fderiv ℝ f p (endUnitAxis (2:Ix3)) ∧
    fderiv ℝ (fun y:X=>f (J (0,y))) x u=
      fderiv ℝ f p (normOriginalPlanarPhysicalPoint u 0)+
      (fderiv ℝ v x u)*fderiv ℝ f p (endUnitAxis (2:Ix3)) := by
  intro p J
  let S := ContinuousLinearMap.inr ℝ ℝ X
  let O := fun w:ℝ=>(w,x)
  let L := ContinuousLinearMap.inl ℝ ℝ X
  let U := NormTransverseCylinder
  have pr : DifferentiableAt ℝ (fun s:U=>s.2) ((0,x):U) := (ContinuousLinearMap.snd ℝ ℝ X).differentiableAt
  have du : DifferentiableAt ℝ (fun s:U=>s.2.1) ((0,x):U) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X)).differentiableAt
  have dw : DifferentiableAt ℝ (fun s:U=>s.2.2) ((0,x):U) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ X)).differentiableAt
  have dJ : DifferentiableAt ℝ J (0,x) := by
    have dh : DifferentiableAt ℝ (fun s:U=>Z+v s.2+s.1) ((0,x):U) :=
      ((differentiableAt_const Z).add (dv.comp (0,x) pr)).add differentiableAt_fst
    exact ((du.smul (differentiableAt_const (endUnitAxis (0:Ix3)))).add
      (dw.smul (differentiableAt_const (endUnitAxis (1:Ix3))))).add
      (dh.smul (differentiableAt_const (endUnitAxis (2:Ix3))))
  have eq : J (0,x)=p := by simp [J,p,normPhysicalUnscaledTransverseCollar]
  have df' : DifferentiableAt ℝ f (J (0,x)) := eq.symm ▸ df
  have jO : HasFDerivAt O L 0 := by
    have F : O=(fun t:ℝ=>L t+(0,x)) := by funext t; simp [O,L]
    rw [F]
    exact (L.hasFDerivAt (x:=(0:ℝ))).add_const (0,x)
  have gh : HasFDerivAt (f ∘ J) ((fderiv ℝ f (J (0,x))).comp (fderiv ℝ J (0,x))) (0,x) :=
    df'.hasFDerivAt.comp (0,x) dJ.hasFDerivAt
  have gO := gh.comp 0 jO
  have gS := gh.comp x S.hasFDerivAt
  have w := norm_actual_physical_w_and_horizontal_axes Z v (0,x) dv (0,0) 1
  have h := norm_actual_physical_w_and_horizontal_axes Z v (0,x) dv u 0
  constructor
  · change fderiv ℝ ((f ∘ J) ∘ O) 0 1=_
    rw [gO.fderiv]
    change fderiv ℝ f (J (0,x)) (fderiv ℝ J (0,x) (1,0))=_
    have W : fderiv ℝ J (0,x) (1,0)=normOriginalPlanarPhysicalPoint 0 (fderiv ℝ v x 0+1) := w
    rw [W,eq]
    simp [normOriginalPlanarPhysicalPoint]
  · change fderiv ℝ ((f ∘ J) ∘ S) x u=_
    have T : fderiv ℝ ((f ∘ J) ∘ S) x=
        ((fderiv ℝ f (J (0,x))).comp (fderiv ℝ J (0,x))).comp S := gS.fderiv
    rw [T]
    change fderiv ℝ f (J (0,x)) (fderiv ℝ J (0,x) (0,u))=_
    have H : fderiv ℝ J (0,x) (0,u)=normOriginalPlanarPhysicalPoint u (fderiv ℝ v x u+0) := h
    rw [H,eq]
    unfold normOriginalPlanarPhysicalPoint
    simp only [add_zero,zero_smul,map_add,map_smul,smul_eq_mul]

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_physical_graph_f_derivative_reads_same_f
