import TOD4_TOD5_S1_ACTUAL_FINITE_NATIVE_SMOOTHING_PAYS_ITS_STRICT_CONORMAL_USING_ONLY_CHARTS_WITH_ACTIVE_SUPPORT_GERMS_R3
import TOD4_TOD5_S1_ACTUAL_THE_SAME_NATIVE_METRIC_AND_OBSERVER_LIPSCHITZ_PRICES_PAY_THE_MOVED_CONE_FOR_INWARD_SMOOTHING_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The old true height is used only as a common value.
Terms with no genuine active support do not need any
global extension of their chart-local approximation. -/
theorem actualS1_true_finite_blend_stays_in_the_same_height_tube_even_with_inactive_charts
    {I : Type*} (S : Finset I) (χ u : I→SpaceModel→ℝ) (x : SpaceModel)
    (h δ : ℝ) (mass : (∑ i∈S,χ i x)=1) (pos : ∀ i∈S,0≤χ i x)
    (err : ∀ i∈S,x∈tsupport (χ i)→|u i x-h|≤δ) :
    |(∑ i∈S,χ i x*u i x)-h|≤δ := by
  classical
  have eq : (∑ i∈S,χ i x*u i x)-h=∑ i∈S,χ i x*(u i x-h) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass,one_mul]
  rw [eq]
  calc
    _ ≤ ∑ i∈S,|χ i x*(u i x-h)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun i=>χ i x*(u i x-h))
    _ ≤ ∑ i∈S,χ i x*δ := by
      apply Finset.sum_le_sum
      intro i H
      by_cases X : x∈tsupport (χ i)
      · rw [abs_mul,abs_of_nonneg (pos i H)]
        exact mul_le_mul_of_nonneg_left (err i H X) (pos i H)
      · have eq : χ i x=0 := notMem_support.mp (fun E=>X (subset_closure E))
        simp [eq]
    _=δ := by rw [←Finset.sum_mul,mass,one_mul]

set_option maxHeartbeats 4400000 in
/-- Test a true conormal against the cone of the final
blended graph, even though each approximant initially
knows its margin only at its own physical graph point.
The vertical is the literal shared clock column, so the
conormal needs no independent sup bound to pay this move. -/
theorem actualS1_finite_smoothing_uses_its_own_blended_original_metric_and_keeps_one_strict_margin
    {I : Type*} (S : Finset I) (χ u : I→SpaceModel→ℝ)
    (x : SpaceModel) (h δ m η ν K : ℝ)
    (δ₀ : 0≤δ) (K₀ : 0≤K) (m₀ : 0<m) (η₀ : 0<η) (ν₀ : 0≤ν)
    (mass : (fun y=>∑ i∈S,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (pos : ∀ i∈S,0≤χ i x)
    (pD : ∀ i∈S,x∈tsupport (χ i)→DifferentiableAt ℝ (χ i) x)
    (uD : ∀ i∈S,x∈tsupport (χ i)→DifferentiableAt ℝ (u i) x)
    (err : ∀ i∈S,x∈tsupport (χ i)→|u i x-h|≤δ)
    (pBound : ∀ v : SpaceModel,(∑ i∈S,|fderiv ℝ (χ i) x v|)≤K*‖v‖)
    (cutoffSmall : δ*K≤m/8)
    (O : Set (ℝ×SpaceModel))
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    {C : NNReal} (gL : LipschitzOnWith C g O)
    (buffer : ∀ t,|t-h|≤δ→(t,x)∈O)
    (pay : (C:ℝ)≤2*ν*η) (loss : (C:ℝ)*(2*δ)≤η)
    (near : ν*(2*δ)≤1/2) (stable : ν*(2*δ)≤m/4)
    (tcol : ∀ q∈O,g q (1,0) (1,0)≤0)
    (sym : ∀ q∈O,∀ v : ℝ×SpaceModel,g q (1,0) v=g q v (1,0))
    (cross : ∀ q∈O,∀ v : ℝ×SpaceModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -2*η)
    (margin : ∀ i∈S,x∈tsupport (χ i)→∀ v : ℝ×SpaceModel,
      g (u i x,x) v v≤0→g (u i x,x) v (1,0)<0→m*‖v‖≤v.1-fderiv ℝ (u i) x v.2) :
    let u' := fun y=>∑ i∈S,χ i y*u i y
    |u' x-h|≤δ ∧ (u' x,x)∈O ∧
      ∀ v : ℝ×SpaceModel,‖v‖=1→g (u' x,x) v v≤0→g (u' x,x) v (1,0)≤0→
        m/8≤v.1-fderiv ℝ u' x v.2 := by
  intro u'
  let e : ℝ×SpaceModel := (1,0)
  let y := (u' x,x)
  have close : |u' x-h|≤δ :=
    actualS1_true_finite_blend_stays_in_the_same_height_tube_even_with_inactive_charts S χ u x h δ
      mass.eq_of_nhds pos err
  have Y : y∈O := buffer _ close
  refine ⟨close,Y,?_⟩
  intro v unit causal future
  have N : ‖e‖=1 := by simp [e,Prod.norm_def]
  have cv : LipschitzOnWith 0 (fun _ : ℝ×SpaceModel=>e) O := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    simp
  have eta : g y v e≤ -2*η := cross y Y v unit causal future
  have common (i : I) (I₀ : i∈S) (I₁ : x∈tsupport (χ i)) :
      m/4≤v.1-fderiv ℝ (u i) x v.2 := by
    let z := (u i x,x)
    have Z : z∈O := buffer _ (err i I₀ I₁)
    have D : dist z y≤2*δ := by
      rw [dist_eq_norm]
      change max ‖u i x-u' x‖ ‖x-x‖≤2*δ
      rw [Real.norm_eq_abs,sub_self,norm_zero]
      apply max_le _ (by positivity)
      have a := abs_sub_le (u i x) h (u' x)
      rw [abs_sub_comm h (u' x)] at a
      linarith only [a,err i I₀ I₁,close]
    have wloss : ((C:ℝ)*1+‖g y‖*((0:NNReal):ℝ))*dist z y≤η := by
      simp only [mul_one,NNReal.coe_zero,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left D C.property).trans loss
    obtain ⟨a,b⟩ :=
      actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
        O g (fun _=>e) gL cv Z Y v unit 1 ‖g y‖ η N.le le_rfl η₀ wloss causal eta
    let ℓ : (ℝ×SpaceModel)→L[ℝ]ℝ :=
      ContinuousLinearMap.fst ℝ ℝ SpaceModel-(fderiv ℝ (u i) x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
    have ℓe : ℓ e≤1 := by simp [ℓ,e]
    have near' : ν*dist z y*‖e‖≤1/2 := by
      rw [N,mul_one]
      exact (mul_le_mul_of_nonneg_left D ν₀).trans near
    have H := actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
      (g z) v e ℓ (dist z y) (C:ℝ) η ν m 1 dist_nonneg η₀ ν₀ pay m₀.le
      a (tcol z Z) (sym z Z v) b unit near' (margin i I₀ I₁) ℓe
    change m/2-ν*1*dist z y≤v.1-fderiv ℝ (u i) x v.2 at H
    have B := (mul_le_mul_of_nonneg_left D ν₀).trans stable
    exact (show m/4≤m/2-ν*1*dist z y by rw [mul_one]; linarith only [B]).trans H
  have nv : ‖v.2‖≤1 := by
    rw [←unit]
    exact le_max_right _ _
  have p' := (pBound v.2).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left nv K₀)
  have H := actualS1_finite_smoothing_conormal_is_strict_from_only_the_true_subordinate_chart_support_germs
    S χ u x v.2 v.1 h (m/4) δ K mass pos pD uD common err δ₀ p'
  exact (show m/8≤m/4-δ*K by linarith only [cutoffSmall]).trans H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_true_finite_blend_stays_in_the_same_height_tube_even_with_inactive_charts
#print axioms EMClassification.Tod4.actualS1_finite_smoothing_uses_its_own_blended_original_metric_and_keeps_one_strict_margin
