import TOD2_NORM_ACTUAL_ANY_ORIENTATION_HODGE_COVARIANCE_R2

/-! True physical Einstein–Maxwell covariance for either sign of
the original regular chart Jacobian. Its sign is held fixed only
in a genuine neighborhood where continuity makes it constant. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f V)
    (fΩ : MapsTo f V Ω) (hJ : ∀ x∈V,IsUnit (actualChartJacobian f x).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) Ω)
    (hF : ∀ i j,ContDiffOn ℝ ∞ (fun x=>F x i j) Ω)
    (sym : ∀ x,(g x).transpose=g x)
    (alt : ∀ x∈Ω,(F x).transpose= -F x)
    (neg : ∀ x∈Ω,(g x).det<0)
    (E : ∀ x∈Ω,EinsteinMaxwellAt g F x) (x : SpaceTimeModel) (hx : x∈V) :
    EinsteinMaxwellAt (actualCoordinatePull f g) (actualCoordinatePull f F) x := by
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  let J := actualChartJacobian f x
  have yV : ∀ᶠ y in 𝓝 x,y∈V := hV.mem_nhds hx
  have yΩ : f x∈Ω := fΩ hx
  have dg (y : SpaceTimeModel) (hy : y∈Ω) : IsUnit (g y).det :=
    isUnit_iff_ne_zero.mpr (neg y hy).ne
  have hn := actual_coordinatePull_negative_det g f x (neg (f x) yΩ) (hJ x hx)
  have fC : ContDiffAt ℝ 2 f x := ((hf x hx).contDiffAt yV).of_le (by simp)
  have Bd (a b : Ix4) : DifferentiableAt ℝ (fun y=>F y a b) (f x) :=
    ((hF a b (f x) yΩ).contDiffAt (hΩ.mem_nhds yΩ)).differentiableAt (by simp)
  have old := E (f x) yΩ
  refine ⟨?_,?_,?_⟩
  · intro i j
    have r := actual_coordinate_Ricci_pull g f V Ω hV hΩ hf fΩ hJ hg sym dg x hx i j
    have s := Tod4.actualEmStress_covariant g G F B (f x) x J (dg _ yΩ)
      (isUnit_iff_ne_zero.mpr hn.ne) (hJ x hx) rfl rfl
    have M : Matrix.of (ricci g (f x))=(2:ℝ) • Matrix.of (emStress g F (f x)) := by
      ext a b
      exact old.1 a b
    have S := congrArg (fun M : Mat=>M i j) s
    rw [r,M,Matrix.mul_smul,Matrix.smul_mul]
    change 2*(J.transpose*Matrix.of (emStress g F (f x))*J) i j=2*emStress G B x i j
    exact congrArg (fun z : ℝ=>2*z) S.symm
  · intro i j k
    rw [actual_coordinate_exteriorDerivative_pull F f x fC Bd (alt _ yΩ)]
    simp only [coordinatePullThree,old.2.1,mul_zero,Finset.sum_const_zero]
  · intro i j k
    let Jd:=fun y=> (actualChartJacobian f y).det
    let s:ℝ:=if 0<Jd x then 1 else -1
    have S : s=1∨s= -1 := by unfold s; split <;> simp
    have S0 : 0<s*Jd x := by
      unfold s
      split
      · rename_i H
        simpa only [one_mul] using H
      · rename_i H
        simpa only [neg_mul,one_mul,neg_pos] using
          (lt_of_le_of_ne (le_of_not_gt H) (isUnit_iff_ne_zero.mp (hJ x hx)))
    have CJ : ContinuousAt Jd x :=
      ((actualMatrix_det_contDiffOn V (actualChartJacobian f)
        (actual_chartJacobian_smoothOn f V hV hf)).contDiffAt yV).continuousAt
    have A : ∀ᶠ y in 𝓝 x,0<s*Jd y := (continuousAt_const.mul CJ).eventually (Ioi_mem_nhds S0)
    let D:Cov2:=fun y=>s • hodgeTwo g F y
    have loc (a b : Ix4) : (fun y=>hodgeTwo G B y a b)=ᶠ[𝓝 x]
        (fun y=>actualCoordinatePull f D y a b) := by
      filter_upwards [yV,A] with y hy P
      exact norm_actual_hodge_pull_with_original_chart_sign g F f y s S (neg _ (fΩ hy)) P a b
    have e (a b d : Ix4) : chartPartial (fun y=>hodgeTwo G B y a b) x d=
        chartPartial (fun y=>actualCoordinatePull f D y a b) x d := by
      unfold chartPartial
      rw [(loc a b).fderiv_eq]
    change exteriorDerivative (hodgeTwo G B) x i j k=0
    have ed : exteriorDerivative (hodgeTwo G B) x i j k=
        exteriorDerivative (actualCoordinatePull f D) x i j k := by
      unfold exteriorDerivative
      rw [e,e,e]
    have HD := actual_hodge_chartSlot_differentiable g F Ω hΩ hg hF neg (f x) yΩ
    have RD (a b:Ix4) : DifferentiableAt ℝ (fun y=>D y a b) (f x) := (HD a b).const_mul s
    have Alt : (D (f x)).transpose= -(D (f x)) := by
      unfold D
      rw [Matrix.transpose_smul,actual_hodge_chartMatrix_skew,smul_neg]
    have De (a b c:Ix4) : exteriorDerivative D (f x) a b c=0 := by
      simpa only [old.2.2,mul_zero] using norm_actual_constant_sign_exteriorDerivative (hodgeTwo g F) (f x) s HD a b c
    rw [ed,actual_coordinate_exteriorDerivative_pull D f x fC RD Alt]
    simp only [coordinatePullThree,De,mul_zero,Finset.sum_const_zero]

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart

