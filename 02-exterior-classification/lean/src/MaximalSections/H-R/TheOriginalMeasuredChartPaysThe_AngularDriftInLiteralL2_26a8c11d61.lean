import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace EMClassification.Tod4
open Filter MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- In the same physical angular coordinates, one bounded coefficient
multiplies the actual original L² representative. This is the
zeroth-order term accompanying a charged-screen gradient column. -/
theorem c30rTod5_the_measured_native_localization_and_its_bounded_drift_coefficient_pay_the_actual_zeroth_order_L2_column
    {Y X:Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ:Measure Y)(ν:Measure X)(read:X→Y)
    (L:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν)
    (lit:∀u:Lp ℝ 2 μ,(L u:X→ℝ)=ᵐ[ν] fun z=>u (read z))
    (a:X→ℝ)(am:Measurable a)(B:ℝ)(Bp:0≤B)(bd:∀z,|a z|≤B) :
    ∃ K:Lp ℝ 2 μ→ₗ[ℝ]Lp ℝ 2 ν,
      (∀u:Lp ℝ 2 μ,(K u:X→ℝ)=ᵐ[ν] fun z=>a z*u (read z)) ∧
      ∀u,‖K u‖≤(B*‖L‖)*‖u‖ := by
  classical
  let f(u:Lp ℝ 2 ν)(x:X):ℝ:=a x*u x
  have mp(u:Lp ℝ 2 ν):MemLp (f u) 2 ν:=
    ((Lp.memLp u).const_mul B).of_le
      (am.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun x=>by
        change ‖a x*u x‖≤‖B*u x‖
        rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg Bp]
        exact mul_le_mul_of_nonneg_right (bd x) (abs_nonneg _))
  let W:Lp ℝ 2 ν→ₗ[ℝ]Lp ℝ 2 ν:={
    toFun:=fun u=>(mp u).toLp (f u)
    map_add':=by
      intro u v
      apply Lp.ext
      filter_upwards [(mp (u+v)).coeFn_toLp,(mp u).coeFn_toLp,(mp v).coeFn_toLp,
        Lp.coeFn_add u v,Lp.coeFn_add ((mp u).toLp (f u)) ((mp v).toLp (f v))] with x h q w pu pv
      change (u+v) x=u x+v x at pu
      change _=((mp u).toLp (f u)) x+((mp v).toLp (f v)) x at pv
      exact h.trans ((show f (u+v) x=f u x+f v x by simp only [f,pu,mul_add]).trans
        (pv.trans (congrArg₂ (·+·) q w)).symm)
    map_smul':=by
      intro t u
      apply Lp.ext
      filter_upwards [(mp (t • u)).coeFn_toLp,(mp u).coeFn_toLp,
        Lp.coeFn_smul t u,Lp.coeFn_smul t ((mp u).toLp (f u))] with x h q pu pv
      change (t • u) x=t*u x at pu
      change _=t*((mp u).toLp (f u)) x at pv
      exact h.trans ((show f (t • u) x=t*f u x by
        simp only [f,pu]; ring).trans (pv.trans (congrArg (t*·) q)).symm) }
  have rv(u:Lp ℝ 2 ν):(W u:X→ℝ)=ᵐ[ν] f u:=(mp u).coeFn_toLp
  have nw(u:Lp ℝ 2 ν):‖W u‖≤B*‖u‖:=by
    have total:‖W u‖≤‖B • u‖:=by
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (rv u)]
      apply ENNReal.toReal_mono (Lp.memLp (B • u)).eLpNorm_ne_top
      refine eLpNorm_mono_ae (mp u).aestronglyMeasurable ?_
      filter_upwards [Lp.coeFn_smul B u] with x hx
      change (B • u) x=B*u x at hx
      change ‖a x*u x‖≤‖(B • u) x‖
      rw [hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg Bp]
      exact mul_le_mul_of_nonneg_right (bd x) (abs_nonneg _)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg Bp] using total
  refine ⟨W.comp L.toLinearMap,?_,?_⟩
  · intro u
    filter_upwards [rv (L u),lit u] with x h q
    exact h.trans (congrArg (a x*·) q)
  · intro u
    exact (nw (L u)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (L.le_opNorm u) Bp)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_measured_native_localization_and_its_bounded_drift_coefficient_pay_the_actual_zeroth_order_L2_column