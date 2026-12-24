import TOD6_HORIZON_ACTUAL_PROJECTED_GEODESIC_ACCELERATION
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonActualProjectedGraphSpray (G : Cov2) (b : SpaceModel → ℝ)
    (p : SpaceModel × SpaceModel) : SpaceModel × SpaceModel :=
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let U := (X p.1,fderiv ℝ X p.1 p.2)
  (p.2,nullAreaGraphProjection ((geodesicField G U).2 -
    fderiv ℝ (fderiv ℝ X) p.1 p.2 p.2))

theorem horizon_actual_projected_graph_spray_eq (G : Cov2) (b : SpaceModel → ℝ)
    (p : SpaceModel × SpaceModel) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    horizonActualProjectedGraphSpray G b p =
      (p.2,-nullAreaGraphProjection (immersionSecond G X p.1 p.2 p.2)) := by
  dsimp only [horizonActualProjectedGraphSpray]
  rw [chartGamma_geodesic,immersionSecond_apply]
  simp only [map_sub,map_add,map_neg]
  abel

theorem horizon_actual_projected_graph_spray_regular
    (G : Cov2) (b : SpaceModel → ℝ) (p : SpaceModel × SpaceModel)
    (hb : ContDiffAt ℝ (1+1+1) b p.1) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    ContDiffAt ℝ 1 (geodesicField G) (X p.1,fderiv ℝ X p.1 p.2) →
    ContDiffAt ℝ 1 (horizonActualProjectedGraphSpray G b) p := by
  dsimp only
  intro hg
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let U := fun q : SpaceModel × SpaceModel => (X q.1,fderiv ℝ X q.1 q.2)
  have hX : ContDiffAt ℝ (1+1+1) X p.1 :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp p.1 (hb.prodMk contDiffAt_id)
  have hp₁ : ContDiffAt ℝ 1 (Prod.fst : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_fst
  have hp₂ : ContDiffAt ℝ 1 (Prod.snd : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_snd
  have hD : ContDiffAt ℝ (1+1) (fderiv ℝ X) p.1 := hX.fderiv_right_succ
  have hD' : ContDiffAt ℝ 1 (fderiv ℝ X) p.1 := hD.of_le (by norm_num)
  have hD₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ X)) p.1 :=
    hD.fderiv_right_succ
  have hU : ContDiffAt ℝ 1 U p :=
    ((hX.of_le (by norm_num : (1 : WithTop ENat) ≤ 1+1+1)).comp p hp₁).prodMk
      ((hD'.comp p hp₁).clm_apply hp₂)
  change ContDiffAt ℝ 1 (geodesicField G) (U p) at hg
  have hAcc : ContDiffAt ℝ 1 (fun q : SpaceModel × SpaceModel => (geodesicField G (U q)).2) p :=
    (hg.comp p hU).snd
  have hH := ((hD₂.comp p hp₁).clm_apply hp₂).clm_apply hp₂
  exact hp₂.prodMk (nullAreaGraphProjection.contDiff.contDiffAt.comp p (hAcc.sub hH))

theorem horizon_actual_projected_graph_spray_regular_two
    (G : Cov2) (b : SpaceModel → ℝ) (p : SpaceModel × SpaceModel)
    (hb : ContDiffAt ℝ (1+1+1+1) b p.1) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    ContDiffAt ℝ (1+1) (geodesicField G) (X p.1,fderiv ℝ X p.1 p.2) →
    ContDiffAt ℝ (1+1) (horizonActualProjectedGraphSpray G b) p := by
  dsimp only
  intro hg
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let U := fun q : SpaceModel × SpaceModel => (X q.1,fderiv ℝ X q.1 q.2)
  have hX : ContDiffAt ℝ (1+1+1+1) X p.1 :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp p.1 (hb.prodMk contDiffAt_id)
  have hp₁ : ContDiffAt ℝ (1+1) (Prod.fst : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_fst
  have hp₂ : ContDiffAt ℝ (1+1) (Prod.snd : (SpaceModel × SpaceModel) → SpaceModel) p :=
    contDiffAt_snd
  have hD : ContDiffAt ℝ (1+1+1) (fderiv ℝ X) p.1 := hX.fderiv_right_succ
  have hD' : ContDiffAt ℝ (1+1) (fderiv ℝ X) p.1 := hD.of_le (by norm_num)
  have hD₂ : ContDiffAt ℝ (1+1) (fderiv ℝ (fderiv ℝ X)) p.1 :=
    hD.fderiv_right_succ
  have hU : ContDiffAt ℝ (1+1) U p :=
    ((hX.of_le (by norm_num : (1+1 : WithTop ENat) ≤ 1+1+1+1)).comp p hp₁).prodMk
      ((hD'.comp p hp₁).clm_apply hp₂)
  change ContDiffAt ℝ (1+1) (geodesicField G) (U p) at hg
  have hAcc : ContDiffAt ℝ (1+1) (fun q : SpaceModel × SpaceModel => (geodesicField G (U q)).2) p :=
    (hg.comp p hU).snd
  have hH := ((hD₂.comp p hp₁).clm_apply hp₂).clm_apply hp₂
  exact hp₂.prodMk (nullAreaGraphProjection.contDiff.contDiffAt.comp p (hAcc.sub hH))

end
end EMClassification
#print axioms EMClassification.horizon_actual_projected_graph_spray_eq
#print axioms EMClassification.horizon_actual_projected_graph_spray_regular
#print axioms EMClassification.horizon_actual_projected_graph_spray_regular_two
