import C30RTod5ARealPositiveBackgroundCoefficientRetainsItsPureJetsAndItsFixedPhysicalLogWeightsR2
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "W" => c30rTod5TruePhysicalLogSquareWeight
local notation "P" => actualOuterPureWeight

theorem c30rTod5_the_same_physical_optical_radius_pays_its_exact_logarithmic_radial_conormal_with_all_cartesian_words
    (l χ:V→ℝ)(R δ M m:ℝ)(R1:1≤R)(δp:0<δ)(M0:0≤M)
    (ls:ContDiffOn ℝ ∞ l (restActualExteriorOpen R))
    (χs:ContDiffOn ℝ ∞ χ (restActualExteriorOpen R))
    (pos:∀x:V,R<‖x‖→0<l x ∧ δ≤χ x ∧ χ x≤M)
    (shape:∀x:V,R<‖x‖→χ x=‖x‖^2/(l x)^2)
    (χ0:actualOuterAllCartesianWeightedRates χ 0 P)
    (χ1:actualOuterAllCartesianWeightedRates (fun x=>χ x-m^2) 1 W):
    ∀i:Ix3,actualOuterAllCartesianWeightedRates
      (fun x=>graphDir (endUnitAxis i) (fun y=>Real.log (l y)) x-
        graphDir (endUnitAxis i) (fun y=>Real.log ‖y‖) x) 2 W:=by
  let O:=restActualExteriorOpen R
  have Oo:IsOpen O:=rest_actual_exterior_isOpen R
  have chiP(x:V)(hx:x∈O):0<χ x:=δp.trans_le (pos x hx).2.1
  have logL:ContDiffOn ℝ ∞ (fun x=>Real.log (l x)) O:=ls.log (fun x hx=>(pos x hx).1.ne')
  have logC:ContDiffOn ℝ ∞ (fun x=>Real.log (χ x)) O:=χs.log (fun x hx=>(chiP x hx).ne')
  have lrEq:EqOn (fun x=>Real.log (l x)+((1/2):ℝ)*Real.log (χ x)) (fun x=>Real.log ‖x‖) O:=by
    intro x hx
    have r0:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have l0:0<l x:=(pos x hx).1
    change Real.log (l x)+(1/2:ℝ)*Real.log (χ x)=Real.log ‖x‖
    rw [shape x hx,Real.log_div (pow_ne_zero _ r0.ne') (pow_ne_zero _ l0.ne'),Real.log_pow,Real.log_pow]
    ring
  have logR:ContDiffOn ℝ ∞ (fun x=>Real.log ‖x‖) O:=(logL.add (contDiffOn_const.mul logC)).congr (fun x hx=>(lrEq hx).symm)
  obtain ⟨invS,inv0⟩:=c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    χ (fun t=>1/t) R δ M R1 δp M0 χs χ0 (fun x hx=>(pos x hx).2)
      (contDiffOn_const.div contDiffOn_id (fun x hx=>(show 0<x from hx).ne'))
  let a:=fun x=>(-(1/2):ℝ)*(1/χ x)
  have aS:ContDiffOn ℝ ∞ a O:=contDiffOn_const.mul invS
  have a0:actualOuterAllCartesianWeightedRates a 0 P:=
    actualOuter_same_pure_word_rates_multiply R (fun _=> (-(1/2):ℝ)) (fun x=>1/χ x) 0 0
      contDiffOn_const invS (actualOuter_same_constant_has_pure_order_zero _) inv0
  intro i
  let b:=graphDir (endUnitAxis i) (fun x=>χ x-m^2)
  have bS:ContDiffOn ℝ ∞ b O:=by
    change ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative [i] (fun x=>χ x-m^2)) O
    exact actualGraph_same_smooth_height_words_regular O Oo (fun x=>χ x-m^2) (χs.sub contDiffOn_const) [i]
  have b2:actualOuterAllCartesianWeightedRates b 2 W:=actualOuter_same_all_cartesian_rate_derivative _ 1 W χ1 i
  have ab:actualOuterAllCartesianWeightedRates (fun x=>a x*b x) 2 W:=by
    simpa only [actualOuterPureWeight,one_mul,zero_add] using
      actualOuter_same_all_cartesian_weighted_rates_multiply R a b 0 2 P W aS bS a0 b2
  refine actualOuter_same_weighted_word_rate_congr_on_end R (fun x=>a x*b x) _ 2 W ?_ ab
  intro x hx
  have hS:=χs.contDiffAt (Oo.mem_nhds hx)
  have hD:=hS.differentiableAt (by simp)
  have bx:b x=fderiv ℝ χ x (endUnitAxis i):=by
    change fderiv ℝ (fun x=>χ x-m^2) x (endUnitAxis i)=_
    rw [(hD.hasFDerivAt.sub_const (m^2)).fderiv]
  have ld:=(logL.contDiffAt (Oo.mem_nhds hx)).differentiableAt (by simp)
  have rd:=(logR.contDiffAt (Oo.mem_nhds hx)).differentiableAt (by simp)
  have cd:HasFDerivAt (fun y=>Real.log (χ y)) ((χ x)⁻¹ • fderiv ℝ χ x) x:=
    (Real.hasDerivAt_log (chiP x hx).ne').comp_hasFDerivAt x hD.hasFDerivAt
  have left:HasFDerivAt (fun y=>Real.log (l y)+((1/2):ℝ)*Real.log (χ y))
      (fderiv ℝ (fun y=>Real.log (l y)) x+(1/2:ℝ) • ((χ x)⁻¹ • fderiv ℝ χ x)) x:=
    ld.hasFDerivAt.add (cd.const_mul _)
  have q:fderiv ℝ (fun y=>Real.log (l y)+(1/2:ℝ)*Real.log (χ y)) x=
      fderiv ℝ (fun y=>Real.log ‖y‖) x:=(lrEq.eventuallyEq_of_mem (Oo.mem_nhds hx)).fderiv_eq
  rw [left.fderiv] at q
  have line:=congrArg (fun A:V→L[ℝ]ℝ=>A (endUnitAxis i)) q
  change a x*b x=fderiv ℝ (fun y=>Real.log (l y)) x (endUnitAxis i)-
    fderiv ℝ (fun y=>Real.log ‖y‖) x (endUnitAxis i)
  rw [bx,←line]
  simp only [a,one_div,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms c30rTod5_the_same_physical_optical_radius_pays_its_exact_logarithmic_radial_conormal_with_all_cartesian_words
end
end EMClassification.Tod4
