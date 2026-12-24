import TOD6_HORIZON_ACTUAL_PROJECTED_GRAPH_SPRAY_R2
import TOD6_HORIZON_GENERATOR_SMOOTH_ODE_TRUE_ARC_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

theorem horizon_actual_projected_graph_spray_smooth_at
    (G : Cov2) (b : SpaceModel → ℝ) (p : SpaceModel × SpaceModel)
    (hb : ContDiffAt ℝ ∞ b p.1) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    ContDiffAt ℝ ∞ (geodesicField G) (X p.1,fderiv ℝ X p.1 p.2) →
    ContDiffAt ℝ ∞ (horizonActualProjectedGraphSpray G b) p := by
  dsimp only
  intro hg
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let U := fun q : SpaceModel × SpaceModel => (X q.1,fderiv ℝ X q.1 q.2)
  have hX : ContDiffAt ℝ ∞ X p.1 :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp p.1 (hb.prodMk contDiffAt_id)
  have hp₁ : ContDiffAt ℝ ∞ (Prod.fst : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_fst
  have hp₂ : ContDiffAt ℝ ∞ (Prod.snd : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_snd
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ X) p.1 := hX.fderiv_right (by simp)
  have hD₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ X)) p.1 := hD.fderiv_right (by simp)
  have hU : ContDiffAt ℝ ∞ U p :=
    (hX.comp p hp₁).prodMk ((hD.comp p hp₁).clm_apply hp₂)
  change ContDiffAt ℝ ∞ (geodesicField G) (U p) at hg
  have hAcc : ContDiffAt ℝ ∞ (fun q : SpaceModel × SpaceModel => (geodesicField G (U q)).2) p :=
    (hg.comp p hU).snd
  have hH := ((hD₂.comp p hp₁).clm_apply hp₂).clm_apply hp₂
  exact hp₂.prodMk (nullAreaGraphProjection.contDiff.contDiffAt.comp p (hAcc.sub hH))

theorem horizon_actual_projected_graph_spray_rest
    (G : Cov2) (b : SpaceModel → ℝ) (x : SpaceModel) :
    horizonActualProjectedGraphSpray G b (x,0) = 0 := by
  unfold horizonActualProjectedGraphSpray
  simp only [map_zero,geodesicField_zero,sub_zero]
  rfl

end
end EMClassification
#print axioms EMClassification.horizon_actual_projected_graph_spray_smooth_at
#print axioms EMClassification.horizon_actual_projected_graph_spray_rest