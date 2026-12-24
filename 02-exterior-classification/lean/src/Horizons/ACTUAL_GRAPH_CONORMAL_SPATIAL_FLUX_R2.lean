import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_actual_graph_conormal_spatial_flux
    (G : Cov2) (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let y := fluxBoxFrame 1 (by norm_num) (b x,x)
    let K := chartGradient G (horizonActualGraphDefining b) y
    ((G y)⁻¹).transpose = (G y)⁻¹ →
    ∀ i : Fin 3,
      (∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j *
        fderiv ℝ b x (nullAreaWrittenAxis j)) + horizonPhysicalGraphC G x i (b x) =
      -(chartVolumeDensity G y * K i.succ) := by
  dsimp only
  intro hSym i
  let y := fluxBoxFrame 1 (by norm_num) (b x,x)
  let r := horizonActualGraphDefining b
  let g := (G y)⁻¹
  let ρ := chartVolumeDensity G y
  let k := chartGradient G r y
  have hDr := (horizon_actual_graph_defining_fderiv b x hb).2.fderiv
  have hT : chartPartial r y 0 = 1 := by
    rw [chartPartial,hDr,sub_apply,ContinuousLinearMap.comp_apply,
      horizon_graphProjection_axes.1,map_zero,sub_zero]
    simp [PiLp.proj_apply,eAxis]
  have hS (j : Fin 3) : chartPartial r y j.succ = -fderiv ℝ b x (nullAreaWrittenAxis j) := by
    rw [chartPartial,hDr,sub_apply,ContinuousLinearMap.comp_apply,
      horizon_graphProjection_axes.2]
    simp [PiLp.proj_apply,eAxis,Fin.succ_ne_zero,Ne.symm]
  have hgSym (a c : Ix4) : g a c = g c a :=
    (congrArg (fun M : Matrix Ix4 Ix4 ℝ => M a c) hSym).symm
  change (∑ j : Fin 3, ρ*g j.succ i.succ * fderiv ℝ b x (nullAreaWrittenAxis j)) -
    ρ*g 0 i.succ = -(ρ*k i.succ)
  have hK : k i.succ = g i.succ 0 - ∑ j : Fin 3, g i.succ j.succ*fderiv ℝ b x (nullAreaWrittenAxis j) := by
    change (g.mulVec (fun j => chartPartial r y j)) i.succ = _
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hT,mul_one]
    simp only [hS,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [hK]
  simp_rw [hgSym _ i.succ,mul_assoc]
  rw [← Finset.mul_sum]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_conormal_spatial_flux
