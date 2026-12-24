import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6

/-! C30R L1004–1011: the actual Christoffel term read by the
conormal is exactly the Hessian of the same totally geodesic graph. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3300000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel
local notation "C" => (ℝ×SpaceModel) ≃L[ℝ] SpaceTimeModel

def normWedgeGraph (L : C) (h : E→ℝ) (x : E) : F := L (h x,x)

def normWedgeGraphTangent (L : C) (h : E→ℝ) (x A : E) : F := L (fderiv ℝ h x A,A)

def normWedgeConormal (L : C) (h : E→ℝ) (x : E) (v : F) : ℝ :=
  (L.symm v).1-fderiv ℝ h x (L.symm v).2

theorem norm_wedge_real_graph_tangent (L : C) (h : E→ℝ) (x A : E)
    (hd : DifferentiableAt ℝ h x) :
    fderiv ℝ (normWedgeGraph L h) x A=normWedgeGraphTangent L h x A := by
  have p := hd.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have q := L.toContinuousLinearMap.hasFDerivAt.comp x p
  change HasFDerivAt (normWedgeGraph L h) _ x at q
  rw [q.fderiv]
  rfl

theorem norm_wedge_real_hessian_unshifted (L : C) (h : E→ℝ) (x A B : E)
    (hd : ContDiffAt ℝ (1+1) h x) :
    fderiv ℝ (fderiv ℝ (normWedgeGraph L h)) x A B=
      L (fderiv ℝ (fderiv ℝ h) x A B,0) := by
  let F₀ := normWedgeGraph L h
  have HH : ContDiffAt ℝ (1+1) F₀ x :=
    L.toContinuousLinearMap.contDiff.contDiffAt.comp x (hd.prodMk contDiffAt_id)
  have D := (hd.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have E₀ := (HH.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hT : (fun y=>fderiv ℝ F₀ y B)=ᶠ[𝓝 x] (fun y=>normWedgeGraphTangent L h y B) := by
    filter_upwards [hd.eventually (by decide)] with y hy
    exact norm_wedge_real_graph_tangent L h y B (hy.differentiableAt (by decide))
  have D1 := (D.hasFDerivAt.clm_apply (hasFDerivAt_const B x)).prodMk (hasFDerivAt_const B x)
  have W := L.toContinuousLinearMap.hasFDerivAt.comp x D1
  have V := E₀.hasFDerivAt.clm_apply (hasFDerivAt_const B x)
  change HasFDerivAt (fun y=>normWedgeGraphTangent L h y B) _ x at W
  have V_eq := congrArg (fun d:E→L[ℝ]F=>d A) (V.fderiv.symm.trans (hT.fderiv_eq.trans W.fderiv))
  simpa [ContinuousLinearMap.flip_apply] using V_eq

theorem norm_wedge_actual_hessian_from_totally_geodesic
    (G : Cov2) (L : C) (h : E→ℝ) (x A B : E)
    (hd : ContDiffAt ℝ (1+1) h x)
    (tangent : normWedgeConormal L h x (immersionSecond G (normWedgeGraph L h) x A B)=0) :
    fderiv ℝ (fderiv ℝ h) x A B =
      -normWedgeConormal L h x (chartGamma G (normWedgeGraph L h x)
        (normWedgeGraphTangent L h x A) (normWedgeGraphTangent L h x B)) := by
  rw [immersionSecond_apply,norm_wedge_real_hessian_unshifted L h x A B hd,
    norm_wedge_real_graph_tangent L h x A (hd.differentiableAt (by decide)),
    norm_wedge_real_graph_tangent L h x B (hd.differentiableAt (by decide))] at tangent
  unfold normWedgeConormal at tangent ⊢
  simp only [map_add,ContinuousLinearEquiv.symm_apply_apply,Prod.fst_add,Prod.snd_add,
    zero_add] at tangent
  linarith only [tangent]

end
end EMClassification
#print axioms EMClassification.norm_wedge_real_graph_tangent
#print axioms EMClassification.norm_wedge_real_hessian_unshifted
#print axioms EMClassification.norm_wedge_actual_hessian_from_totally_geodesic
