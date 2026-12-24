import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable

namespace EMClassification.Tod4
open Set Function MeasureTheory
open scoped ENNReal Topology NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

theorem c30rTod5_true_coordinate_density_follows_its_actual_measurable_equivalence
    {X Y:Type*} [MeasurableSpace X][MeasurableSpace Y] (e:X≃ᵐY)(vol:Measure X)
    (d:X→ℝ≥0∞):
    Measure.map e (vol.withDensity d)=
      (Measure.map e vol).withDensity (fun x=>d (e.symm x)) := by
  classical
  ext T Tm
  rw [Measure.map_apply e.measurable Tm,withDensity_apply _ (Tm.preimage e.measurable),
    withDensity_apply _ Tm,←lintegral_indicator (Tm.preimage e.measurable),
    ←lintegral_indicator Tm,lintegral_map_equiv]
  apply lintegral_congr
  intro z
  by_cases h:e z∈T
  · simp only [Set.indicator_of_mem h,e.symm_apply_apply]
    exact Set.indicator_of_mem (show z∈e ⁻¹' T from h) _
  · simp only [Set.indicator_of_notMem h]
    exact Set.indicator_of_notMem (show z∉e ⁻¹' T from h) _

/-- Restrict the true measured angular room after rewriting the same
chart by its actual positive affine scale. The area density on that
unit square is the original density on the very same physical points
times the square of the scale. No new angular measure is chosen. -/
theorem c30rTod5_an_actual_positive_affine_angular_writing_transports_the_original_area_with_its_exact_square_Jacobian
    (vol:Measure Ω)[vol.IsAddHaarMeasure]
    (q₀ z₀:Ω)(a:ℝ)(ap:0<a)
    (d:Ω→ℝ)(U:Set Ω)(Um:MeasurableSet U) :
    let A:=fun z:Ω=>q₀+a • (z-z₀)
    let B:=fun z:Ω=>z₀+a⁻¹ • (z-q₀)
    Measure.map B ((vol.withDensity (fun z=>ENNReal.ofReal (d z))).restrict U)=
      (vol.withDensity (fun z=>ENNReal.ofReal (a^2*d (A z)))).restrict (A ⁻¹' U) := by
  classical
  intro A B
  have La:∀z,A (B z)=z:=by
    intro z
    change q₀+a • (z₀+a⁻¹ • (z-q₀)-z₀)=z
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ap.ne',one_smul]
    abel
  have Lb:∀z,B (A z)=z:=by
    intro z
    change z₀+a⁻¹ • (q₀+a • (z-z₀)-q₀)=z
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
    abel
  have Am:Measurable A:=(continuous_const.add ((continuous_id.sub continuous_const).const_smul a)).measurable
  have Bm:Measurable B:=(continuous_const.add ((continuous_id.sub continuous_const).const_smul a⁻¹)).measurable
  let e:Ω≃ᵐΩ:={
    toEquiv:={toFun:=B,invFun:=A,left_inv:=La,right_inv:=Lb}
    measurable_toFun:=Bm
    measurable_invFun:=Am }
  have bm:B=(fun z:Ω=>(z₀-a⁻¹ • q₀)+z)∘fun z:Ω=>a⁻¹ • z:=by
    funext z
    change z₀+a⁻¹ • (z-q₀)=z₀-a⁻¹ • q₀+a⁻¹ • z
    rw [smul_sub]
    abel
  have two:Module.finrank ℝ Ω=2:=by
    simp [Module.finrank_prod]
  have mapB:Measure.map B vol=ENNReal.ofReal (a^2) • vol:=by
    have tr:Measurable (fun z:Ω=>(z₀-a⁻¹ • q₀)+z):=
      (continuous_const.add continuous_id).measurable
    have sm:Measurable (fun z:Ω=>a⁻¹ • z):=measurable_const_smul _
    rw [bm,←Measure.map_map tr sm,
       Measure.map_addHaar_smul vol (inv_ne_zero ap.ne'),Measure.map_smul,map_add_left_eq_self,two,
       inv_pow,inv_inv,abs_of_nonneg (sq_nonneg a)]
    all_goals exact tr.aemeasurable
  let f:=fun z=>ENNReal.ofReal (d z)
  have em:MeasurableSet (A ⁻¹' U):=Um.preimage Am
  have back:B ⁻¹' (A ⁻¹' U)=U:=by ext z; simp only [mem_preimage,La]
  change Measure.map e ((vol.withDensity f).restrict U)=_
  have res:Measure.map e ((vol.withDensity f).restrict U)=
      (Measure.map e (vol.withDensity f)).restrict (A ⁻¹' U):=by
    calc
      _ = Measure.map e ((vol.withDensity f).restrict (B ⁻¹' (A ⁻¹' U))) :=
        congrArg (fun T:Set Ω=>Measure.map e ((vol.withDensity f).restrict T)) back.symm
      _ = _ := (Measure.restrict_map_of_aemeasurable e.measurable.aemeasurable em).symm
  rw [res,c30rTod5_true_coordinate_density_follows_its_actual_measurable_equivalence e vol f]
  change ((Measure.map B vol).withDensity (fun z=>f (A z))).restrict (A ⁻¹' U)=_
  rw [mapB,withDensity_smul_measure,←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun w:Ω→ℝ≥0∞=>(vol.withDensity w).restrict (A ⁻¹' U))
  funext z
  change ENNReal.ofReal (a^2)*ENNReal.ofReal (d (A z))=ENNReal.ofReal (a^2*d (A z))
  exact (ENNReal.ofReal_mul (sq_nonneg a)).symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_positive_affine_angular_writing_transports_the_original_area_with_its_exact_square_Jacobian