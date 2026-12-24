import integration_tod3.StationaryActualCoordinateEM

/-! Read an actual affine-time product in the written 4D variables,
without interchanging the distinguished time axis and a spatial
coordinate. Also verify true inverse-map Jacobians are units. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualAxisRepackLinear : SpaceTimeModel ≃ₗ[ℝ] ℝ×SpaceModel where
  toFun y := (y 0,WithLp.toLp 2 (fun j : Fin 3=>y j.succ))
  invFun v := WithLp.toLp 2 (Fin.cons v.1 (fun j=>v.2 j))
  left_inv y := by
    ext j
    refine Fin.cases ?_ (fun k=>?_) j
    · rfl
    · rfl
  right_inv v := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  map_add' y z := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  map_smul' r y := by
    apply Prod.ext
    · rfl
    · ext j
      rfl

def actualAxisRepack : SpaceTimeModel ≃L[ℝ] ℝ×SpaceModel :=
  actualAxisRepackLinear.toContinuousLinearEquiv

theorem actual_axisRepack_time (y : SpaceTimeModel) :
    (actualAxisRepack y).1=axisRead 0 y := rfl

theorem actual_axisRepack_axis0 :
    actualAxisRepack (eAxis 0)=(1,0) := by
  apply Prod.ext
  · rfl
  · ext j
    simp [actualAxisRepack,actualAxisRepackLinear,eAxis,Fin.succ_ne_zero]

theorem actual_axisRepack_translate (y : SpaceTimeModel) (t : ℝ) :
    actualAxisRepack (y+t • eAxis 0)=((actualAxisRepack y).1+t,(actualAxisRepack y).2) := by
  rw [map_add,map_smul,actual_axisRepack_axis0]
  apply Prod.ext
  · change (actualAxisRepack y).1+t*1=(actualAxisRepack y).1+t
    rw [mul_one]
  · change (actualAxisRepack y).2+t • (0:SpaceModel)=(actualAxisRepack y).2
    rw [smul_zero,add_zero]

theorem actual_chartJacobian_unit_of_local_inverse
    (f k : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k (f x))
    (inv : (fun y=>k (f y)) =ᶠ[𝓝 x] id) :
    IsUnit (actualChartJacobian f x).det := by
  have e (a : Ix4) : (fun y=>k (f y) a)=ᶠ[𝓝 x] (fun y : SpaceTimeModel=>y a) :=
    inv.mono (fun y hy=>congrArg (fun z : SpaceTimeModel=>z a) hy)
  let J := actualChartJacobian f x
  let R := actualChartJacobian k (f x)
  have mul : R*J=1 := by
    ext a b
    have read := actual_scalarChartPartial_comp f (fun y=>k y a) x b hf
      ((axisRead a).differentiableAt.comp _ hk)
    change chartPartial (fun y=>k (f y) a) x b=∑ r,J r b*R a r at read
    have u : chartPartial (fun y=>k (f y) a) x b=(eAxis b) a := by
      unfold chartPartial
      rw [(e a).fderiv_eq]
      exact (congrArg (fun L : SpaceTimeModel→L[ℝ] ℝ=>L (eAxis b))
        (axisRead a).hasFDerivAt.fderiv)
    rw [u] at read
    rw [Matrix.mul_apply,Matrix.one_apply]
    change _=(eAxis b) a
    rw [read]
    apply Finset.sum_congr rfl; intro r _
    ring
  have Q := congrArg Matrix.det mul
  rw [Matrix.det_mul,Matrix.det_one] at Q
  apply isUnit_iff_ne_zero.mpr
  intro hz
  change J.det=0 at hz
  rw [hz,mul_zero] at Q
  exact zero_ne_one Q

theorem actual_contDiffOn_finite_chartSum {I : Type*} (s : Finset I)
    (V : Set SpaceTimeModel) (p : I→SpaceTimeModel→ℝ)
    (hp : ∀ i∈s,ContDiffOn ℝ ∞ (p i) V) :
    ContDiffOn ℝ ∞ (fun x=>∑ i∈s,p i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiffOn_const
  | @insert a s na IH =>
    simp only [Finset.sum_insert na]
    exact (hp a (Finset.mem_insert_self a s)).add
      (IH (fun i hi=>hp i (Finset.mem_insert_of_mem hi)))

theorem actual_coordinatePull_smoothOn
    (B : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hB : ∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) Ω) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>actualCoordinatePull f B y a b) V := by
  have J (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>actualChartJacobian f y i j) V :=
    actual_chartJacobian_smoothOn f V hV hf i j
  have C (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>B (f y) i j) V :=
    (hB i j).comp hf fΩ
  simp only [actualCoordinatePull,Matrix.mul_apply,Matrix.transpose_apply]
  exact actual_contDiffOn_finite_chartSum Finset.univ V _ (fun c _=>
    (actual_contDiffOn_finite_chartSum Finset.univ V _ (fun d _=>(J d a).mul (C d c))).mul (J c b))

#print axioms actual_axisRepack_translate
#print axioms actual_chartJacobian_unit_of_local_inverse
#print axioms actual_coordinatePull_smoothOn
end
end EMClassification.Tod3.ChartCovariance

