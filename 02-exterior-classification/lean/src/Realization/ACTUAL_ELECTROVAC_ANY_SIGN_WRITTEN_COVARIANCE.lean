import TOD2_NORM_ACTUAL_ANY_ORIENTATION_HODGE_COVARIANCE_R2

/-! The same actual coordinate Einstein-Maxwell pullback needs
no orientation restriction for the equation: the true change
of Hodge sign is locally constant and cancels in the closed row. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 750000 in
theorem actual_EinsteinMaxwell_pull_written_chart_of_fixed_true_sign
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f V)
    (fΩ : MapsTo f V Ω) (s:ℝ) (sgn:s=1∨s= -1)
    (hJ : ∀ x∈V,0<s*(actualChartJacobian f x).det)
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
  have jU (y : SpaceTimeModel) (hy : y∈V) : IsUnit (actualChartJacobian f y).det :=
    isUnit_iff_ne_zero.mpr (fun e=>by have Y:=hJ y hy; rw [e,mul_zero] at Y; exact (lt_irrefl 0 Y))
  have dg (y : SpaceTimeModel) (hy : y∈Ω) : IsUnit (g y).det :=
    isUnit_iff_ne_zero.mpr (neg y hy).ne
  have hn := actual_coordinatePull_negative_det g f x (neg (f x) yΩ) (jU x hx)
  have fC : ContDiffAt ℝ 2 f x := ((hf x hx).contDiffAt yV).of_le (by simp)
  have Bd (a b : Ix4) : DifferentiableAt ℝ (fun y=>F y a b) (f x) :=
    ((hF a b (f x) yΩ).contDiffAt (hΩ.mem_nhds yΩ)).differentiableAt (by simp)
  have old := E (f x) yΩ
  refine ⟨?_,?_,?_⟩
  · intro i j
    have r := actual_coordinate_Ricci_pull g f V Ω hV hΩ hf fΩ jU hg sym dg x hx i j
    have s := Tod4.actualEmStress_covariant g G F B (f x) x J (dg _ yΩ)
      (isUnit_iff_ne_zero.mpr hn.ne) (jU x hx) rfl rfl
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
    let H:Cov2:=fun y=>s • hodgeTwo g F y
    have loc (a b : Ix4) : (fun y=>hodgeTwo G B y a b)=ᶠ[𝓝 x]
        (fun y=>actualCoordinatePull f H y a b) :=
      yV.mono (fun y hy=>norm_actual_hodge_pull_with_original_chart_sign g F f y s sgn
        (neg _ (fΩ hy)) (hJ y hy) a b)
    have e (a b d : Ix4) : chartPartial (fun y=>hodgeTwo G B y a b) x d=
        chartPartial (fun y=>actualCoordinatePull f H y a b) x d := by
      unfold chartPartial
      rw [(loc a b).fderiv_eq]
    change exteriorDerivative (hodgeTwo G B) x i j k=0
    have ed : exteriorDerivative (hodgeTwo G B) x i j k=
        exteriorDerivative (actualCoordinatePull f H) x i j k := by
      unfold exteriorDerivative
      rw [e,e,e]
    have hd (a b:Ix4) : DifferentiableAt ℝ (fun z=>hodgeTwo g F z a b) (f x) :=
      actual_hodge_chartSlot_differentiable g F Ω hΩ hg hF neg _ yΩ a b
    have Hs (a b:Ix4) : DifferentiableAt ℝ (fun y=>H y a b) (f x) := (hd a b).const_mul s
    have A : (H (f x)).transpose= -H (f x) := by
      dsimp only [H]
      rw [Matrix.transpose_smul,actual_hodge_chartMatrix_skew,smul_neg]
    have hZ (a b c:Ix4) : exteriorDerivative H (f x) a b c=0 := by
      rw [show exteriorDerivative H (f x) a b c=s*exteriorDerivative (hodgeTwo g F) (f x) a b c from
        norm_actual_constant_sign_exteriorDerivative (hodgeTwo g F) (f x) s hd a b c,old.2.2,mul_zero]
    rw [ed,actual_coordinate_exteriorDerivative_pull H f x fC Hs A]
    simp only [coordinatePullThree,hZ,mul_zero,Finset.sum_const_zero]


end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.actual_EinsteinMaxwell_pull_written_chart_of_fixed_true_sign
