import TOD4_KOMAR_TRUE_LOWER_HESSIAN_R3
import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2
import integration_tod3.PairedFluxActualArbitraryBookSwitch
import integration_tod3.PairedFluxActualVector

/-! C30R's lapse derivative can be read directly by differentiating
the true lapse -g'(Y,n) and using the same Killing two-form.
This also gives the mixed-normal row without dividing by N; the
scalar threshold derivative is then read from the actual fields. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_chart_two_bilinear_axis_read
    (G : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    chartB G x (eAxis i) (eAxis j)=G x i j := by
  rw [chartB_eval]
  have ea (i a : Ix4) : eAxis i a=(if a=i then (1:ℝ) else 0) := rfl
  simp [ea,mul_ite]

theorem actual_writtenKillingTwo_on_real_mixed_directions
    (G : Cov2) (Y : SpaceTimeModel→SpaceTimeModel) (x u v : SpaceTimeModel)
    (h : MetricConnectionAt G x) (Yd : DifferentiableAt ℝ Y x)
    (hk : ∀ A B,chartB G x (normChartNabla G Y x A) B+
      chartB G x A (normChartNabla G Y x B)=0) :
    chartB (writtenKillingTwo G Y) x u v=2*chartB G x (normChartNabla G Y x u) v := by
  let L := fderiv ℝ Y x+(chartGamma G x).flip (Y x)
  change chartB (writtenKillingTwo G Y) x u v=2*chartB G x (L u) v
  have eq (i j : Ix4) : chartB (writtenKillingTwo G Y) x (eAxis i) (eAxis j)=
      2*chartB G x (L (eAxis i)) (eAxis j) := by
    rw [actual_chart_two_bilinear_axis_read]
    exact writtenKillingTwo_eq_twoNabla_point G Y x h Yd hk i j
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_lapse_gradient_from_same_Killing_and_normal
    (G : Cov2) (Y n : SpaceTimeModel→SpaceTimeModel)
    (e : Ix3→SpaceTimeModel) (π : SpaceTimeModel→L[ℝ]SpaceModel) (x : SpaceTimeModel)
    (N : SpaceModel→ℝ) (X c : Tangent) (K : M3)
    (h : MetricConnectionAt G x)
    (yd : DifferentiableAt ℝ Y x) (nd : DifferentiableAt ℝ n x)
    (Nd : DifferentiableAt ℝ N (π x))
    (hk : ∀ A B,chartB G x (normChartNabla G Y x A) B+
      chartB G x A (normChartNabla G Y x B)=0)
    (normG : (fun y=>chartB G y (n y) (n y))=ᶠ[𝓝 x](fun _ => (-1:ℝ)))
    (lapseG : (N ∘ π)=ᶠ[𝓝 x](fun y=> -chartB G y (Y y) (n y)))
    (P : ∀ i,π (e i)=endUnitAxis i)
    (split : Y x=N (π x) • n x+∑ i,X i • e i)
    (shape : ∀ i j,chartB G x (normChartNabla G n x (e i)) (e j)=
      K i j+(N (π x)/2)*horizontalCurvatureMatrix c i j) :
    actualNativeScalarAxisDifferential N (π x)=
      (fun i=>-(chartB (writtenKillingTwo G Y) x (e i) (n x))/2)-
        matrixAt K X-(N (π x)/2) • cross3 X c := by
  have pairD (U V : SpaceTimeModel→SpaceTimeModel)
      (Ud : DifferentiableAt ℝ U x) (Vd : DifferentiableAt ℝ V x) (w : SpaceTimeModel) :
      fderiv ℝ (fun y=>chartB G y (U y) (V y)) x w=
        chartB G x (normChartNabla G U x w) (V x)+chartB G x (U x) (normChartNabla G V x w) := by
    let r := normChartLine x w
    have r0 : r 0=x := by simp [r,normChartLine]
    have hh := h.pair_deriv (normChartLine_jet x w) r0
      (norm_chart_line_differentiates U w Ud) (norm_chart_line_differentiates V w Vd)
    have hh' : HasDerivAt ((fun y=>chartB G y (U y) (V y)) ∘ r)
        (chartB G x (normChartNabla G U x w) (V x)+chartB G x (U x) (normChartNabla G V x w)) 0 := by
      change HasDerivAt (fun s=>chartB G (normChartLine x w s) (U (normChartLine x w s)) (V (normChartLine x w s))) _ 0
      change normChartLine x w 0=x at r0
      simpa only [Function.comp_apply,r0,normChartNabla] using hh
    have H : DifferentiableAt ℝ (fun y=>chartB G y (U y) (V y)) x :=
      ((h.B.differentiableAt (by decide)).clm_apply Ud).clm_apply Vd
    exact (norm_chart_line_differentiates _ w H).unique hh'
  have O (i : Ix3) : chartB G x (n x) (normChartNabla G n x (e i))=0 := by
    have Z (w : SpaceTimeModel) : fderiv ℝ (fun y=>chartB G y (n y) (n y)) x w=0 := by
      rw [normG.fderiv_eq,(hasFDerivAt_const (-1:ℝ) x).fderiv,zero_apply]
    have Q := pairD n n nd nd (e i)
    rw [Z,h.symm (normChartNabla G n x (e i)) (n x)] at Q
    linarith only [Q]
  have dN (i : Ix3) : normCutSpatialPartial N (π x) i=
      -(chartB G x (normChartNabla G Y x (e i)) (n x)+
        chartB G x (Y x) (normChartNabla G n x (e i))) := by
    have F := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (e i)) lapseG.fderiv_eq
    have L := (Nd.hasFDerivAt.comp x π.hasFDerivAt).fderiv
    have R (w : SpaceTimeModel) : fderiv ℝ (fun y=> -chartB G y (Y y) (n y)) x w=
        -fderiv ℝ (fun y=>chartB G y (Y y) (n y)) x w := by
      rw [fderiv_fun_neg]
      rfl
    unfold normCutSpatialPartial
    rw [L,ContinuousLinearMap.comp_apply,P i,R,pairD Y n yd nd] at F
    exact F
  have shapeSum (i : Ix3) : chartB G x (Y x) (normChartNabla G n x (e i))=
      matrixAt K X i+(N (π x)/2)*cross3 X c i := by
    let ζ := normChartNabla G n x (e i)
    change chartB G x (Y x) ζ=_
    let L := (chartB G x).flip ζ
    change L (Y x)=_
    rw [split,map_add,map_smul,map_sum]
    have Ln : L (n x)=0 := O i
    rw [Ln,smul_zero,zero_add]
    simp_rw [map_smul,smul_eq_mul]
    have Le (j : Ix3) : L (e j)=chartB G x ζ (e j) := h.symm _ _
    simp_rw [Le]
    change (∑ j,X j*chartB G x (normChartNabla G n x (e i)) (e j))=_
    simp only [shape,matrixAt,horizontalCurvatureMatrix,cross3,Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  funext i
  change normCutSpatialPartial N (π x) i=
    -(chartB (writtenKillingTwo G Y) x (e i) (n x))/2-
      matrixAt K X i-(N (π x)/2)*cross3 X c i
  rw [dN,shapeSum,actual_writtenKillingTwo_on_real_mixed_directions G Y x (e i) (n x) h yd hk]
  ring

theorem actual_true_threshold_differential_from_lapse_and_potential
    (h : SpatialCov2) (p N t : SpaceModel→ℝ) (x : SpaceModel)
    (P : DifferentiableAt ℝ p x) (N₁ : DifferentiableAt ℝ N x)
    (d : p x+2≠0)
    (same : t=ᶠ[𝓝 x](fun y=>(4/5)*(N y/(p y+2)))) :
    actualNativeFrameD h t x=
      ((4/5)*(p x+2)⁻¹) •
        (actualNativeFrameD h N x-(N x*(p x+2)⁻¹) • actualNativeFrameD h p x) := by
  have read (i : Ix3) :
      normCutSpatialPartial t x i=
        (4/5)*(p x+2)⁻¹*
          (normCutSpatialPartial N x i-(N x*(p x+2)⁻¹)*normCutSpatialPartial p x i) := by
    let r := fun s : ℝ=>x+s • endUnitAxis i
    have r0 : r 0=x := by simp [r]
    have Q := actual_threshold_derivative (p:=p ∘ r) (n:=N ∘ r) (x:=0)
      (by simpa only [Function.comp_apply,r0] using d)
      (actual_native_scalar_hasAxisDeriv p x i P) (actual_native_scalar_hasAxisDeriv N x i N₁)
    have rs : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_id.smul contDiff_const)
    have C := rs.continuous.continuousAt (x:=0)
    have I : Tendsto r (𝓝 (0:ℝ)) (𝓝 x) := by
      change Tendsto r (𝓝 (0:ℝ)) (𝓝 (r 0)) at C
      rwa [r0] at C
    have eq : (t ∘ r)=ᶠ[𝓝 0](fun y=>(4/5)*((N ∘ r) y/((p ∘ r) y+2))) :=
      same.comp_tendsto I
    have Q' := Q.congr_of_eventuallyEq eq
    have S₀ : DifferentiableAt ℝ t x := by
      have A : DifferentiableAt ℝ (fun y=>(4/5)*(N y/(p y+2))) x :=
        by
          have Dp : DifferentiableAt ℝ (fun y : SpaceModel=>p y+2) x :=
            P.add (differentiableAt_const (2:ℝ))
          have Dinv : DifferentiableAt ℝ (fun y : SpaceModel=>(p y+2)⁻¹) x :=
            (differentiableAt_inv d).comp x Dp
          have F₁ : DifferentiableAt ℝ (fun y : SpaceModel=>N y*(p y+2)⁻¹) x := N₁.mul Dinv
          have F₂ : DifferentiableAt ℝ (fun y : SpaceModel=>(4/5)*(N y*(p y+2)⁻¹)) x :=
            F₁.const_mul (4/5:ℝ)
          convert F₂ using 1
          funext y
          simp only [div_eq_mul_inv]
      exact A.congr_of_eventuallyEq same
    have E := (actual_native_scalar_hasAxisDeriv t x i S₀).unique Q'
    simpa only [Function.comp_apply,r0] using E
  unfold actualNativeFrameD actualNativeFrameCovector
  rw [←Matrix.mulVec_smul,←Matrix.mulVec_sub,←Matrix.mulVec_smul]
  congr 1
  funext i
  exact read i

#print axioms actual_writtenKillingTwo_on_real_mixed_directions
#print axioms actual_lapse_gradient_from_same_Killing_and_normal
#print axioms actual_true_threshold_differential_from_lapse_and_potential
end
end EMClassification.Tod3.SwitchedFlux