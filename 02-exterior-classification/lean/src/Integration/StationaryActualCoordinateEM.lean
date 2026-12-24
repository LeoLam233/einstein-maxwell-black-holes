import integration_tod3.StationaryActualCoordinateRicci
import integration_tod3.StationaryActualCoordinateExterior
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2

/-! Coordinate invariance of all three equations in the actual
written Einstein–Maxwell definition. This takes genuinely varying
coordinate Jacobians and the same two-form, not a fresh chart
solution with separately assumed equations. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_coordinatePull_negative_det
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hdet : (g (f x)).det < 0) (hJ : IsUnit (actualChartJacobian f x).det) :
    (actualCoordinatePull f g x).det < 0 := by
  let J := actualChartJacobian f x
  have hsq : 0<J.det^2 := sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hJ)
  have Q : (J.transpose*g (f x)*J).det=J.det^2*(g (f x)).det := by
    simp only [Matrix.det_mul,Matrix.det_transpose]
    ring
  change (J.transpose*g (f x)*J).det < 0
  rw [Q]
  exact mul_neg_of_pos_of_neg hsq hdet

theorem actual_hodge_chartSlot_differentiable
    (g F : Cov2) (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hF : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω)
    (hdet : ∀ y∈Ω,(g y).det<0)
    (x : SpaceTimeModel) (hx : x∈Ω) (i j : Ix4) :
    DifferentiableAt ℝ (fun y=>hodgeTwo g F y i j) x := by
  have Hd := actualMatrix_det_contDiffOn Ω g hg
  have dd : DifferentiableAt ℝ (fun y=>(g y).det) x :=
    (Hd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have sq : DifferentiableAt ℝ (fun y=>Real.sqrt (-(g y).det)) x :=
    dd.neg.sqrt (neg_ne_zero.mpr (hdet x hx).ne)
  have di (a b : Ix4) : DifferentiableAt ℝ (fun y=>((g y)⁻¹ : Mat) a b) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn Ω g hg (fun y hy=>(hdet y hy).ne) a b
      x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have db (a b : Ix4) : DifferentiableAt ℝ (fun y=>F y a b) x :=
    ((hF a b x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have dr (a b : Ix4) : DifferentiableAt ℝ (fun y=>raiseTwo g F y a b) x := by
    unfold raiseTwo
    exact DifferentiableAt.fun_sum (fun u _=>DifferentiableAt.fun_sum
      (fun v _=>((di a u).mul (di b v)).mul (db u v)))
  unfold hodgeTwo
  have divSq : DifferentiableAt ℝ (fun y=>Real.sqrt (-(g y).det)/2) x := by
    simpa only [div_eq_mul_inv,mul_comm] using sq.const_mul ((2:ℝ)⁻¹)
  exact divSq.mul (DifferentiableAt.fun_sum (fun a _=>
    DifferentiableAt.fun_sum (fun b _=>(dr a b).const_mul (leviCivita i j a b))))

theorem actual_coordinate_hodge_pull_pos
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hdet : (g (f x)).det < 0) (hJ : 0<(actualChartJacobian f x).det)
    (i j : Ix4) :
    hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f F) x i j=
      actualCoordinatePull f (hodgeTwo g F) x i j := by
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  let J := actualChartJacobian f x
  have neg := actual_coordinatePull_negative_det g f x hdet (isUnit_iff_ne_zero.mpr hJ.ne')
  have P := Tod4.physicalPointDual_covariant (g (f x)) (G x) (F (f x)) (B x) J 1 1
    (Or.inl rfl) (Or.inl rfl) hdet neg rfl rfl (by simpa only [one_mul] using hJ)
  have H (a b : Ix4) := Tod4.physicalPointDual_eq_coord g F (f x) 1 a b
  have Hm : Tod4.physicalPointDual (g (f x)) (F (f x)) 1=hodgeTwo g F (f x) := by
    ext a b
    simpa only [one_mul] using H a b
  have out := congrArg (fun M : Mat=>M i j) P
  rw [Hm,Tod4.physicalPointDual_eq_coord G B x 1 i j,one_mul] at out
  exact out

theorem actual_hodge_chartMatrix_skew (g F : Cov2) (x : SpaceTimeModel) :
    (hodgeTwo g F x).transpose= -hodgeTwo g F x := by
  ext a b
  exact (by simpa only [Tod4.writtenFixedHodge,one_mul] using
    Tod4.writtenFixedHodge_skew g F 1 x b a : hodgeTwo g F x b a= -hodgeTwo g F x a b)

set_option maxHeartbeats 750000 in
theorem actual_EinsteinMaxwell_pull_written_chart
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f V)
    (fΩ : MapsTo f V Ω) (hJ : ∀ x∈V,0<(actualChartJacobian f x).det)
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
    isUnit_iff_ne_zero.mpr (hJ y hy).ne'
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
    have loc (a b : Ix4) : (fun y=>hodgeTwo G B y a b)=ᶠ[𝓝 x]
        (fun y=>actualCoordinatePull f (hodgeTwo g F) y a b) :=
      yV.mono (fun y hy=>actual_coordinate_hodge_pull_pos g F f y (neg _ (fΩ hy)) (hJ y hy) a b)
    have e (a b d : Ix4) : chartPartial (fun y=>hodgeTwo G B y a b) x d=
        chartPartial (fun y=>actualCoordinatePull f (hodgeTwo g F) y a b) x d := by
      unfold chartPartial
      rw [(loc a b).fderiv_eq]
    change exteriorDerivative (hodgeTwo G B) x i j k=0
    have ed : exteriorDerivative (hodgeTwo G B) x i j k=
        exteriorDerivative (actualCoordinatePull f (hodgeTwo g F)) x i j k := by
      unfold exteriorDerivative
      rw [e,e,e]
    rw [ed,actual_coordinate_exteriorDerivative_pull (hodgeTwo g F) f x fC
      (actual_hodge_chartSlot_differentiable g F Ω hΩ hg hF neg _ yΩ)
      (actual_hodge_chartMatrix_skew g F _)]
    simp only [coordinatePullThree,old.2.2,mul_zero,Finset.sum_const_zero]

#print axioms actual_coordinate_hodge_pull_pos
#print axioms actual_EinsteinMaxwell_pull_written_chart
end
end EMClassification.Tod3.ChartCovariance

