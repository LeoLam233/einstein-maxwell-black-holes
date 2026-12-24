import integration_tod3.SpinDiracCS
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! C30R L5001–5005 and the graph appendix: a true Poincaré
approximation on every interval cell, at the correct h² integral
scale. This is a reusable step rather than an assumed compact
embedding for the spinor sequence. -/
namespace EMClassification.Tod3.SpinCompactness

open Set Filter MeasureTheory

noncomputable section

theorem length_constant_integral {a b : ℝ} (ab : a≤b) (c : ℝ) :
    (∫ _ in Ioc a b,c)=c*(b-a) := by
  rw [setIntegral_const,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ab),
    smul_eq_mul,mul_comm]

theorem actual_cell_oscillation_ordered {a b x y : ℝ} {u du : ℝ→ℝ}
    (uc : Continuous du) (d : ∀ t,HasDerivAt u (du t) t)
    (hx : x∈Icc a b) (hy : y∈Icc a b) (xy:x≤y) :
    (u x-u y)^2≤(b-a)*(∫ t in Ioc a b,du t^2) := by
  have ab := hx.1.trans hx.2
  have i₂ : IntegrableOn (fun t=>du t^2) (Ioc x y) := ((uc.pow 2).intervalIntegrable x y).1
  have one₂ : IntegrableOn (fun _ : ℝ => (1:ℝ)^2) (Ioc x y) :=
    (intervalIntegrable_const (a:=x) (b:=y)).1
  have bnd := (EMClassification.Tod3.SpinEnd.weighted_cauchy_schwarz
    (μ:=volume.restrict (Ioc x y)) (f:=du) (g:=fun _=>1)
    uc.aestronglyMeasurable continuous_const.aestronglyMeasurable i₂ one₂).2
  simp only [mul_one,one_pow] at bnd
  rw [length_constant_integral xy 1,one_mul] at bnd
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=x) (b:=y) (fun t _=>d t) (uc.intervalIntegrable x y)
  rw [intervalIntegral.integral_of_le xy] at ft
  rw [ft] at bnd
  have n₁ : 0≤∫ t in Ioc x y,du t^2 := integral_nonneg fun t=>sq_nonneg _
  have n₂ : 0≤y-x := sub_nonneg.mpr xy
  have ad : (∫ t in Ioc x y,du t^2)≤∫ t in Ioc a b,du t^2 := by
    exact setIntegral_mono_set ((uc.pow 2).intervalIntegrable a b).1
      (Eventually.of_forall fun t=>sq_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc hx.1 hy.2))
  have l : y-x≤b-a := by linarith only [hx.1,hy.2]
  have p := mul_le_mul ad l n₂ (n₁.trans ad)
  rw [show (u x-u y)^2=(u y-u x)^2 by ring]
  exact bnd.trans (by simpa [mul_comm] using p)

theorem actual_cell_oscillation {a b x y : ℝ} {u du : ℝ→ℝ}
    (uc : Continuous du) (d : ∀ t,HasDerivAt u (du t) t)
    (hx : x∈Icc a b) (hy : y∈Icc a b) :
    (u x-u y)^2≤(b-a)*(∫ t in Ioc a b,du t^2) := by
  rcases le_total x y with h|h
  · exact actual_cell_oscillation_ordered uc d hx hy h
  · rw [show (u x-u y)^2=(u y-u x)^2 by ring]
    exact actual_cell_oscillation_ordered uc d hy hx h
def intervalAverage (u : ℝ→ℝ) (a b : ℝ) : ℝ :=
  (∫ t in Ioc a b,u t)/(b-a)

theorem actual_cell_poincare {a b : ℝ} {u du : ℝ→ℝ}
    (ab : a<b) (uc : Continuous du) (d : ∀ t,HasDerivAt u (du t) t) :
    (∫ x in Ioc a b,(u x-intervalAverage u a b)^2)≤
      (b-a)^2*(∫ t in Ioc a b,du t^2) := by
  have ucont : Continuous u := continuous_iff_continuousAt.mpr fun t=>(d t).continuousAt
  let L := b-a
  let E := ∫ t in Ioc a b,du t^2
  have Lp : 0<L := sub_pos.mpr ab
  have point (x : ℝ) (xx : x∈Ioc a b) : (u x-intervalAverage u a b)^2≤L*E := by
    let f : ℝ→ℝ := fun t=>u x-u t
    have fc : Continuous f := continuous_const.sub ucont
    have i₂ : IntegrableOn (fun t=>f t^2) (Ioc a b) := ((fc.pow 2).intervalIntegrable a b).1
    have one₂ : IntegrableOn (fun _ : ℝ => (1:ℝ)^2) (Ioc a b) :=
      (intervalIntegrable_const (a:=a) (b:=b)).1
    have bnd := (EMClassification.Tod3.SpinEnd.weighted_cauchy_schwarz
      (μ:=volume.restrict (Ioc a b)) (f:=f) (g:=fun _=>1)
      fc.aestronglyMeasurable continuous_const.aestronglyMeasurable i₂ one₂).2
    simp only [mul_one,one_pow] at bnd
    rw [length_constant_integral ab.le 1,one_mul] at bnd
    have ex : (∫ t in Ioc a b,f t)=L*(u x-intervalAverage u a b) := by
      unfold f intervalAverage
      rw [integral_sub (intervalIntegrable_const (a:=a) (b:=b) (c:=u x)).1
        (ucont.intervalIntegrable a b).1,length_constant_integral ab.le]
      change _ = L*(u x-(∫ t in Ioc a b,u t)/L)
      field_simp [Lp.ne']
      ring
    have total : (∫ t in Ioc a b,f t^2)≤(L*E)*L := by
      rw [←length_constant_integral ab.le (L*E)]
      exact setIntegral_mono_on i₂ (intervalIntegrable_const (a:=a) (b:=b) (c:=L*E)).1
        measurableSet_Ioc (fun y hy=>actual_cell_oscillation uc d (Ioc_subset_Icc_self xx) (Ioc_subset_Icc_self hy))
    have sq := bnd.trans (mul_le_mul_of_nonneg_right total Lp.le)
    rw [ex,mul_pow] at sq
    by_contra! bad
    nlinarith only [sq,mul_lt_mul_of_pos_left bad (sq_pos_of_pos Lp)]
  have B : IntegrableOn (fun x=>(u x-intervalAverage u a b)^2) (Ioc a b) :=
    (((ucont.sub continuous_const).pow 2).intervalIntegrable a b).1
  calc
    _ ≤ ∫ x in Ioc a b,L*E := setIntegral_mono_on B
      (intervalIntegrable_const (a:=a) (b:=b) (c:=L*E)).1 measurableSet_Ioc point
    _ = _ := by rw [length_constant_integral ab.le]; dsimp [L,E]; ring

#print axioms actual_cell_oscillation
#print axioms actual_cell_poincare

end
end EMClassification.Tod3.SpinCompactness
