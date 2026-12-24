import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4
import TOD4_SCHAUDER_RADIAL_INTEGRALS_R2
import TOD4_GRAPH_OUTER_HEIGHT_RADIAL_R3

/-! Actual C30R near-ball cancellation price on full Euclidean R³:
after subtracting the same h(x), the true singular Hessian kernel
is integrable, with the specified rate R^α/α. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphNewtonNearHolder (α R r : ℝ) : ℝ :=
  (Ioo (0:ℝ) R).indicator (fun r=>r^(α-3)) r

theorem graphNewtonNearHolder_rpow_weight (α R : ℝ) :
    (fun r : ℝ=>r^2 • graphNewtonNearHolder α R r)=
      (Ioo (0:ℝ) R).indicator (fun r=>r^(α-1)) := by
  funext r
  by_cases hr : r∈Ioo (0:ℝ) R
  · rw [graphNewtonNearHolder,indicator_of_mem hr,indicator_of_mem hr,smul_eq_mul,←Real.rpow_natCast,
      ←Real.rpow_add hr.1,show (↑(2:ℕ):ℝ)+(α-3)=α-1 by push_cast; ring]
  · simp only [graphNewtonNearHolder,indicator_of_notMem hr,smul_zero]

theorem actualNewton_full_nearHolder_radial (α R : ℝ) (hα : 0<α) (hR : 0<R) :
    Integrable (fun x : SpaceModel=>graphNewtonNearHolder α R ‖x‖) ∧
      (∫ x : SpaceModel,graphNewtonNearHolder α R ‖x‖)=(4*Real.pi)*(R^α/α) := by
  let C := Ioo (0:ℝ) R
  have hsub : C⊆Ioi 0 := Ioo_subset_Ioi_self
  have hd : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  have h0 : -1<α-1 := by linarith only [hα]
  have hI : IntegrableOn (fun r : ℝ=>r^(α-1)) C volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=R) h0).1.mono_set Ioo_subset_Ioc_self
  have hI' : IntegrableOn (C.indicator (fun r : ℝ=>r^(α-1))) (Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hI).integrableOn
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure SpaceModel),hd]
    exact (show IntegrableOn (fun r : ℝ=>r^2 • graphNewtonNearHolder α R r) (Ioi 0) volume from
      (graphNewtonNearHolder_rpow_weight α R).symm ▸ hI')
  · rw [integral_fun_norm_addHaar (volume : Measure SpaceModel),hd]
    change (3:ℕ) • (volume : Measure SpaceModel).real (ball 0 1) •
      (∫ r : ℝ in Ioi 0,r^2 • graphNewtonNearHolder α R r)=_
    rw [graphNewtonNearHolder_rpow_weight,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR.le,
      graphSchauder_near_radial_exact α R hα hR]
    simp only [Measure.real]
    rw [EuclideanSpace.volume_ball_fin_three (0 : SpaceModel) 1]
    have hπ : 0≤Real.pi*4/3 := by positivity
    simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal hπ,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    ring

theorem actualNewton_nearHolder_integrable_and_price
    (h : SpaceModel→ℝ) (hm : Measurable h) (x : SpaceModel) (α R C : ℝ)
    (hα : 0<α) (hR : 0<R) (hC : 0≤C)
    (hH : ∀ y,|h (x-y)-h x|≤C*‖y‖^α) (i j : Ix3) :
    let F := fun y=>graphNewtonHessian y i j*(h (x-y)-h x)
    IntegrableOn F (ball 0 R) (volume : Measure SpaceModel) ∧
      (∫ y in ball (0:SpaceModel) R,|F y|)≤4*C*(R^α/α) := by
  let F := fun y=>graphNewtonHessian y i j*(h (x-y)-h x)
  let g := fun y : SpaceModel=>graphNewtonNearHolder α R ‖y‖
  let D := 4*graphNewtonScale*C
  have hD : 0≤D := by dsimp [D,graphNewtonScale]; positivity
  have hg : Integrable g := (actualNewton_full_nearHolder_radial α R hα hR).1
  have p (y : SpaceModel) (hy : y∈ball (0:SpaceModel) R) : |F y|≤D*g y := by
    by_cases hy0 : y=0
    · subst y
      have H : h (x-(0:SpaceModel))-h x=0 := by simp
      simp only [F,H,mul_zero,abs_zero,g,norm_zero,graphNewtonNearHolder,indicator_of_notMem
        (show (0:ℝ)∉Ioo 0 R by simp),le_refl]
    have hyR : ‖y‖<R := by simpa only [mem_ball,dist_zero_right] using hy
    have hY : 0<‖y‖ := norm_pos_iff.mpr hy0
    have hK := actualNewton_hessian_size y i j hy0
    rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(3/2):ℝ)= -3 by norm_num] at hK
    have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
    have hP := mul_le_mul hK (hH y) (abs_nonneg _) (by positivity : 0≤4*graphNewtonScale*‖y‖^(-3:ℝ))
    change |graphNewtonHessian y i j*(h (x-y)-h x)|≤D*graphNewtonNearHolder α R ‖y‖
    rw [abs_mul,graphNewtonNearHolder,indicator_of_mem (show ‖y‖∈Ioo (0:ℝ) R from ⟨hY,hyR⟩)]
    refine hP.trans_eq ?_
    calc
      _ = D*(‖y‖^(-3:ℝ)*‖y‖^α) := by dsimp [D]; ring
      _ = _ := by rw [←Real.rpow_add hY,show (-3:ℝ)+α=α-3 by ring]
  have hF : Measurable F := by
    let P (i : Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have hQ : Measurable graphNewtonQ := by
      rw [show graphNewtonQ=(fun y : SpaceModel=>‖y‖^2) from funext graphNewtonQ_norm]
      exact measurable_norm.pow_const 2
    have hQ₁ : Measurable (fun y=>graphNewtonQ y^(-(3/2):ℝ)) := hQ.pow_const _
    have hQ₂ : Measurable (fun y=>graphNewtonQ y^(-(5/2):ℝ)) := hQ.pow_const _
    have hx (k : Ix3) : Measurable (fun y : SpaceModel=>y k) := (P k).continuous.measurable
    have hR₂ : Measurable (fun y=>(3:ℝ)*graphNewtonQ y^(-(5/2):ℝ)*y i*y j) :=
      ((measurable_const.mul hQ₂).mul (hx i)).mul (hx j)
    have hK : Measurable (fun y=>graphNewtonHessian y i j) :=
      measurable_const.mul ((hQ₁.mul measurable_const).sub hR₂)
    have hm₁ : Measurable (fun y : SpaceModel=>h (x-y)-h x) :=
      (hm.comp (measurable_const.sub measurable_id)).sub measurable_const
    exact hK.mul hm₁
  have hM : IntegrableOn F (ball (0:SpaceModel) R) :=
    (hg.const_mul D).integrableOn.mono' hF.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_ball).mono (fun y hy=>by simpa only [Real.norm_eq_abs] using p y hy))
  refine ⟨hM,?_⟩
  have hp : (∫ y in ball (0:SpaceModel) R,|F y|)≤∫ y in ball (0:SpaceModel) R,D*g y := by
    exact integral_mono_ae (by simpa only [Real.norm_eq_abs] using hM.norm) (hg.const_mul D).integrableOn
      ((ae_restrict_mem measurableSet_ball).mono p)
  have hOff : (ball (0:SpaceModel) R).indicator g=g := by
    funext y
    by_cases hy : y∈ball (0:SpaceModel) R
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hN : ¬‖y‖<R := by simpa only [mem_ball,dist_zero_right] using hy
      change 0=graphNewtonNearHolder α R ‖y‖
      rw [graphNewtonNearHolder,indicator_of_notMem (fun hr=>hN hr.2)]
  have hEq : (∫ y in ball (0:SpaceModel) R,g y)=(∫ y,g y) := by
    rw [←integral_indicator measurableSet_ball,hOff]
  rw [integral_const_mul,hEq,(actualNewton_full_nearHolder_radial α R hα hR).2] at hp
  have dE : D*(4*Real.pi)*(R^α/α)=4*C*(R^α/α) := by
    dsimp [D,graphNewtonScale]
    field_simp [Real.pi_ne_zero,hα.ne']
  exact hp.trans_eq (by rw [←mul_assoc,dE])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_full_nearHolder_radial
#print axioms EMClassification.Tod4.actualNewton_nearHolder_integrable_and_price