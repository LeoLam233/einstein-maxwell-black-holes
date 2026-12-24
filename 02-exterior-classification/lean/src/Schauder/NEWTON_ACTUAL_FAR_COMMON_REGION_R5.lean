import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_HOLDER_R3

/-! Bound the actual compensated difference on any common far
region of two truncated Newton integrals. The radial estimate
includes the true three-dimensional Haar factor and the gap 1−α. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_Hessian_slot_measurable (i j : Ix3) :
    Measurable (fun y=>graphNewtonHessian y i j) := by
  let P (k : Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
  have hQ : Measurable graphNewtonQ := by
    rw [show graphNewtonQ=(fun y : SpaceModel=>‖y‖^2) from funext graphNewtonQ_norm]
    exact measurable_norm.pow_const 2
  have hQ₁ : Measurable (fun y=>graphNewtonQ y^(-(3/2):ℝ)) := hQ.pow_const _
  have hQ₂ : Measurable (fun y=>graphNewtonQ y^(-(5/2):ℝ)) := hQ.pow_const _
  have hx (k : Ix3) : Measurable (fun y : SpaceModel=>y k) := (P k).continuous.measurable
  have hR : Measurable (fun y=>(3:ℝ)*graphNewtonQ y^(-(5/2):ℝ)*y i*y j) :=
    ((measurable_const.mul hQ₂).mul (hx i)).mul (hx j)
  exact measurable_const.mul ((hQ₁.mul measurable_const).sub hR)

theorem actualNewton_far_common_region_bound
    (h : SpaceModel→ℝ) (hm : Measurable h) (x d : SpaceModel)
    (α C : ℝ) (hα : α<1) (hC : 0≤C) (hd : d≠0)
    (hH : ∀ y,|h (x-y)-h x|≤C*‖y‖^α) (i j : Ix3)
    (S : Set SpaceModel) (hS : MeasurableSet S) (hS' : ∀ y∈S,2*‖d‖<‖y‖) :
    let F := fun y=>(graphNewtonHessian (y+d) i j-graphNewtonHessian y i j)*(h (x-y)-h x)
    IntegrableOn F S ∧
      (∫ y in S,|F y|)≤(384*graphNewtonScale*C)*(4*Real.pi)*((2:ℝ)^(α-1)*‖d‖^α/(1-α)) := by
  let F := fun y=>(graphNewtonHessian (y+d) i j-graphNewtonHessian y i j)*(h (x-y)-h x)
  let s := ‖d‖
  let A := 384*graphNewtonScale*C
  let G := fun y : SpaceModel=>graphNewtonFarHolder α s ‖y‖
  have hs : 0<s := norm_pos_iff.mpr hd
  have hA : 0≤A := by unfold A graphNewtonScale; positivity
  have hG (y : SpaceModel) : 0≤G y := indicator_nonneg (fun r _=>Real.rpow_nonneg (norm_nonneg y) _) _
  have hg := (actualNewton_full_farHolder_radial α s hα hs).1
  have hF : Measurable F := by
    have K := actualNewton_Hessian_slot_measurable i j
    exact ((K.comp (measurable_id.add measurable_const)).sub K).mul
      ((hm.comp (measurable_const.sub measurable_id)).sub measurable_const)
  have hDom : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict S,|F y|≤(A*s)*G y :=
    (ae_restrict_mem hS).mono (fun y hy=>actualNewton_far_difference_pointwise_price h x d y α C hC hd
      (hS' y hy) (hH y) i j)
  have hInt : IntegrableOn F S := (hg.const_mul (A*s)).integrableOn.mono' hF.aestronglyMeasurable
    (hDom.mono fun _ p=>by simpa only [Real.norm_eq_abs] using p)
  refine ⟨hInt,?_⟩
  have v := integral_mono_ae hInt.abs (hg.const_mul (A*s)).integrableOn hDom
  have I : IntegrableOn (fun y=>A*s*G y) Set.univ (volume : Measure SpaceModel) :=
    (hg.const_mul (A*s)).integrableOn
  have u : (∫ y in S,A*s*G y)≤∫ y in Set.univ,A*s*G y :=
    setIntegral_mono_set I
      (Eventually.of_forall (fun y=>mul_nonneg (mul_nonneg hA hs.le) (hG y)))
      (Eventually.of_forall (fun y (_ : y∈S)=>mem_univ y))
  have E : (∫ y in Set.univ,A*s*G y)=
      A*(s*(∫ y : SpaceModel,graphNewtonFarHolder α s ‖y‖)) := by
    rw [setIntegral_univ,integral_const_mul]
    ring
  rw [E,(actualNewton_full_farHolder_radial α s hα hs).2] at u
  exact v.trans (u.trans_eq (by ring))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_Hessian_slot_measurable
#print axioms EMClassification.Tod4.actualNewton_far_common_region_bound