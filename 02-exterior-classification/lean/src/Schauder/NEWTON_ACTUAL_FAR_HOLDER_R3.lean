import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DIFFERENCE_R6
import TOD4_SCHAUDER_NEWTON_ACTUAL_NEAR_HOLDER_R3

/-! True Euclidean r^(α−4) far budget and the corresponding
difference of two actual Newton kernel slots. The source is
renormalized at the *same* center. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphNewtonFarHolder (α s r : ℝ) : ℝ :=
  (Ioi (2*s)).indicator (fun r=>r^(α-4)) r

theorem graphNewtonFarHolder_rpow_weight (α s : ℝ) (hs : 0<s) :
    (fun r : ℝ=>r^2 • graphNewtonFarHolder α s r)=
      (Ioi (2*s)).indicator (fun r=>r^(α-2)) := by
  funext r
  by_cases hr : r∈Ioi (2*s)
  · have r0 : 0<r := (by positivity : 0<2*s).trans hr
    rw [graphNewtonFarHolder,indicator_of_mem hr,indicator_of_mem hr,smul_eq_mul,←Real.rpow_natCast,
      ←Real.rpow_add r0,show (↑(2:ℕ):ℝ)+(α-4)=α-2 by push_cast;ring]
  · simp only [graphNewtonFarHolder,indicator_of_notMem hr,smul_zero]

theorem actualNewton_full_farHolder_radial (α s : ℝ) (hα : α<1) (hs : 0<s) :
    Integrable (fun x : SpaceModel=>graphNewtonFarHolder α s ‖x‖) ∧
      s*(∫ x : SpaceModel,graphNewtonFarHolder α s ‖x‖)=
        (4*Real.pi)*((2:ℝ)^(α-1)*s^α/(1-α)) := by
  let C := Ioi (2*s)
  have hL : 0<2*s := by positivity
  have hSub : C⊆Ioi 0 := Ioi_subset_Ioi hL.le
  have hd : Module.finrank ℝ SpaceModel=3 := finrank_euclideanSpace_fin
  have p : α-2< -1 := by linarith only [hα]
  have hI : IntegrableOn (fun r : ℝ=>r^(α-2)) C volume :=
    (integrableOn_Ioi_rpow_iff hL).mpr p
  have hI' : IntegrableOn (C.indicator (fun r : ℝ=>r^(α-2))) (Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hI).integrableOn
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure SpaceModel),hd]
    exact (show IntegrableOn (fun r : ℝ=>r^2 • graphNewtonFarHolder α s r) (Ioi 0) volume from
      (graphNewtonFarHolder_rpow_weight α s hs).symm ▸ hI')
  · rw [integral_fun_norm_addHaar (volume : Measure SpaceModel),hd]
    change s*((3:ℕ) • (volume : Measure SpaceModel).real (ball 0 1) •
      (∫ r : ℝ in Ioi 0,r^2 • graphNewtonFarHolder α s r))=_
    rw [graphNewtonFarHolder_rpow_weight α s hs,setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr hSub]
    have f := graphSchauder_far_radial_exact α s hα hs
    simp only [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,one_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3),nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    change s*(3*((Real.pi*4/3)*(∫ r in Ioi (2*s),r^(α-2))))=_
    rw [show s*(3*((Real.pi*4/3)*(∫ r in Ioi (2*s),r^(α-2))))=
      (4*Real.pi)*(s*(∫ r in Ioi (2*s),r^(α-2))) by ring,f]

theorem actualNewton_far_difference_pointwise_price
    (h : SpaceModel→ℝ) (x d y : SpaceModel) (α C : ℝ) (_hC : 0≤C)
    (hd : d≠0) (hy : 2*‖d‖<‖y‖)
    (hH : |h (x-y)-h x|≤C*‖y‖^α) (i j : Ix3) :
    |(graphNewtonHessian (y+d) i j-graphNewtonHessian y i j)*(h (x-y)-h x)| ≤
      (384*graphNewtonScale*C)*‖d‖*graphNewtonFarHolder α ‖d‖ ‖y‖ := by
  have hs : 0<‖d‖ := norm_pos_iff.mpr hd
  have hy0 : 0<‖y‖ := (by positivity : 0<2*‖d‖).trans hy
  have hS : ‖y+d-y‖≤‖y‖/2 := by
    rw [add_sub_cancel_left]
    linarith only [hy]
  have hK := actualNewton_hessian_far_segment_difference y (y+d) i j (norm_pos_iff.mp hy0) hS
  rw [add_sub_cancel_left] at hK
  rw [abs_mul,graphNewtonFarHolder,indicator_of_mem (show ‖y‖∈Ioi (2*‖d‖) from hy)]
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  refine (mul_le_mul hK hH (abs_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (384*graphNewtonScale*C)*‖d‖*(‖y‖^(-4:ℝ)*‖y‖^α) := by ring
    _ = _ := by rw [←Real.rpow_add hy0,show (-4:ℝ)+α=α-4 by ring]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_full_farHolder_radial
#print axioms EMClassification.Tod4.actualNewton_far_difference_pointwise_price