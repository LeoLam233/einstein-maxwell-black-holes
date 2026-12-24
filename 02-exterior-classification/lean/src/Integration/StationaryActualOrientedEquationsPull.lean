import integration_tod3.StationaryActualCoordinateEM

/-! Transport the equations in the chart's actual physical
orientation, regardless of what orientation the ambient atlas
chart used. In particular the transformed magnetic two-form is
exactly the original physical dual read into the new chart. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_coordinate_hodge_pull_signed
    (g F D : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (s : ℝ) (hs : s=1 ∨ s= -1) (hdet : (g (f x)).det<0)
    (orient : 0<s*(actualChartJacobian f x).det)
    (same : ∀ a b,D (f x) a b=s*hodgeTwo g F (f x) a b) (i j : Ix4) :
    hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f F) x i j=
      actualCoordinatePull f D x i j := by
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  let J := actualChartJacobian f x
  have unit : IsUnit J.det := isUnit_iff_ne_zero.mpr (fun hz=>by
    rw [hz,mul_zero] at orient
    exact (lt_irrefl _ orient))
  have gnew := actual_coordinatePull_negative_det g f x hdet unit
  have P := Tod4.physicalPointDual_covariant (g (f x)) (G x) (F (f x)) (B x) J 1 s
    (Or.inl rfl) hs hdet gnew rfl rfl (by simpa only [one_mul] using orient)
  have old : Tod4.physicalPointDual (g (f x)) (F (f x)) s=D (f x) := by
    ext a b
    rw [Tod4.physicalPointDual_eq_coord,same a b]
  have t := congrArg (fun K : Mat=>K i j) P
  rw [old,Tod4.physicalPointDual_eq_coord G B x 1 i j,one_mul] at t
  exact t

theorem actual_Einstein_pull_without_orientation
    (g F : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f V)
    (fΩ : MapsTo f V Ω) (hJ : ∀ x∈V,IsUnit (actualChartJacobian f x).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) Ω)
    (sym : ∀ x,(g x).transpose=g x) (neg : ∀ x∈Ω,(g x).det<0)
    (x : SpaceTimeModel) (hx : x∈V)
    (old : ∀ a b,ricci g (f x) a b=2*emStress g F (f x) a b)
    (i j : Ix4) :
    ricci (actualCoordinatePull f g) x i j=
      2*emStress (actualCoordinatePull f g) (actualCoordinatePull f F) x i j := by
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  let J := actualChartJacobian f x
  have dg (y : SpaceTimeModel) (hy : y∈Ω) : IsUnit (g y).det :=
    isUnit_iff_ne_zero.mpr (neg y hy).ne
  have n := actual_coordinatePull_negative_det g f x (neg (f x) (fΩ hx)) (hJ x hx)
  have r := actual_coordinate_Ricci_pull g f V Ω hV hΩ hf fΩ hJ hg sym dg x hx i j
  have s := Tod4.actualEmStress_covariant g G F B (f x) x J (dg _ (fΩ hx))
    (isUnit_iff_ne_zero.mpr n.ne) (hJ x hx) rfl rfl
  have M : Matrix.of (ricci g (f x))=(2:ℝ)•Matrix.of (emStress g F (f x)) := by
    ext a b
    exact old a b
  have S := congrArg (fun K : Mat=>K i j) s
  rw [r,M,Matrix.mul_smul,Matrix.smul_mul]
  change 2*(J.transpose*Matrix.of (emStress g F (f x))*J) i j=2*emStress G B x i j
  exact congrArg (fun z : ℝ=>2*z) S.symm

theorem actual_EM_with_physical_orientation
    (g F D : Cov2) (s : SpaceTimeModel→ℝ)
    (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hJ : ∀ x∈V,IsUnit (actualChartJacobian f x).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) Ω)
    (sym : ∀ x,(g x).transpose=g x) (neg : ∀ x∈Ω,(g x).det<0)
    (hF : ∀ x∈Ω,∀ a b,DifferentiableAt ℝ (fun y=>F y a b) x)
    (hD : ∀ x∈Ω,∀ a b,DifferentiableAt ℝ (fun y=>D y a b) x)
    (skF : ∀ x∈Ω,(F x).transpose= -F x) (skD : ∀ x∈Ω,(D x).transpose= -D x)
    (hs : ∀ x∈Ω,s x=1 ∨ s x= -1) (sig : ∀ x∈V,0<s (f x)*(actualChartJacobian f x).det)
    (read : ∀ x∈Ω,∀ a b,D x a b=s x*hodgeTwo g F x a b)
    (eq : ∀ x∈Ω,EinsteinMaxwellAt g F x)
    (dDc : ∀ x∈Ω,∀ i j k,exteriorDerivative D x i j k=0)
    (x : SpaceTimeModel) (hx : x∈V) :
    EinsteinMaxwellAt (actualCoordinatePull f g) (actualCoordinatePull f F) x := by
  let G := actualCoordinatePull f g
  let B := actualCoordinatePull f F
  have yV : ∀ᶠ y in 𝓝 x,y∈V := hV.mem_nhds hx
  have old := eq _ (fΩ hx)
  have fc : ContDiffAt ℝ 2 f x := ((hf x hx).contDiffAt yV).of_le (by simp)
  refine ⟨actual_Einstein_pull_without_orientation g F f V Ω hV hΩ hf fΩ hJ hg sym neg x hx old.1,?_,?_⟩
  · intro i j k
    rw [actual_coordinate_exteriorDerivative_pull F f x fc (hF _ (fΩ hx)) (skF _ (fΩ hx))]
    simp only [coordinatePullThree,old.2.1,mul_zero,Finset.sum_const_zero]
  · intro i j k
    have L (a b : Ix4) : (fun y=>hodgeTwo G B y a b)=ᶠ[𝓝 x]
        (fun y=>actualCoordinatePull f D y a b) :=
      yV.mono (fun y hy=>actual_coordinate_hodge_pull_signed g F D f y (s (f y)) (hs _ (fΩ hy))
        (neg _ (fΩ hy)) (sig y hy) (read _ (fΩ hy)) a b)
    have dL (a b t : Ix4) : chartPartial (fun y=>hodgeTwo G B y a b) x t=
        chartPartial (fun y=>actualCoordinatePull f D y a b) x t := by
      unfold chartPartial
      rw [(L a b).fderiv_eq]
    have J : exteriorDerivative (hodgeTwo G B) x i j k=
        exteriorDerivative (actualCoordinatePull f D) x i j k := by
      unfold exteriorDerivative
      rw [dL,dL,dL]
    rw [J,actual_coordinate_exteriorDerivative_pull D f x fc (hD _ (fΩ hx)) (skD _ (fΩ hx))]
    simp only [coordinatePullThree,dDc (f x) (fΩ hx),mul_zero,Finset.sum_const_zero]

#print axioms actual_coordinate_hodge_pull_signed
#print axioms actual_Einstein_pull_without_orientation
#print axioms actual_EM_with_physical_orientation
end
end EMClassification.Tod3.ChartCovariance

