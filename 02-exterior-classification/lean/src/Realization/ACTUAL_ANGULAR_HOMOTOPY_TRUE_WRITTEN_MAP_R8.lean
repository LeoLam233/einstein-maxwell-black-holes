import TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_TRUE_ANGULAR_COLUMNS_R3
import integration_tod3.StationaryActualCoordinateExterior
import integration_tod3.SpinActualSpaceCubeVolume

/-! The actual spherical homotopy uses genuine derivatives of the
same three Euclidean sphere parameters, not a surrogate sphere measure. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Tod3.ChartCovariance Tod3.SpinCompactness
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1760000
local notation "E" => SpaceTimeModel

def actualSphereHomotopySpatialInclusion : SpaceModel →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun v=>WithLp.toLp 2 (Fin.cases 0 (fun j:Ix3=>v j))
    map_add':=fun x y=>by ext i; fin_cases i <;> first | rfl | exact (zero_add (0:ℝ)).symm
    map_smul':=fun c x=>by ext i; fin_cases i <;> first | rfl | exact (mul_zero c).symm }

def actualSphereHomotopyWrittenMap (b:ℝ→SpaceModel) (r:ℝ→ℝ) (z:E):E:=
  actualSphereHomotopySpatialInclusion
    (b (z 3)+r (z 3) • angularDirection (z 1) (z 2))

def actualAngularParameters (θ φ s:ℝ):E:=WithLp.toLp 2 ![0,θ,φ,s]

theorem original_actual_angular_homotopy_is_smooth
    (b:ℝ→SpaceModel) (r:ℝ→ℝ) (B:ContDiff ℝ ∞ b) (R:ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (actualSphereHomotopyWrittenMap b r) := by
  let L:Spatial≃L[ℝ]SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
  have D : ContDiff ℝ ∞
      (fun z:E=>![Real.sin (z 1)*Real.cos (z 2),Real.sin (z 1)*Real.sin (z 2),Real.cos (z 1)]) := by
    apply contDiff_pi.mpr
    intro i
    have d₁:ContDiff ℝ ∞ (fun z:E=>z 1):=(axisRead 1).contDiff
    have d₂:ContDiff ℝ ∞ (fun z:E=>z 2):=(axisRead 2).contDiff
    fin_cases i
    · exact d₁.sin.mul d₂.cos
    · exact d₁.sin.mul d₂.sin
    · exact d₁.cos
  exact actualSphereHomotopySpatialInclusion.contDiff.comp
    ((B.comp (axisRead 3).contDiff).add ((R.comp (axisRead 3).contDiff).smul (L.contDiff.comp D)))

theorem original_actual_angular_parameters_three_axis_shifts
    (θ φ s t:ℝ) :
    actualAngularParameters θ φ s+t • eAxis 1=actualAngularParameters (θ+t) φ s∧
    actualAngularParameters θ φ s+t • eAxis 2=actualAngularParameters θ (φ+t) s∧
    actualAngularParameters θ φ s+t • eAxis 3=actualAngularParameters θ φ (s+t) := by
  have q (i j:Ix4) : eAxis i j=(if j=i then 1 else 0):=by
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · ext j
    fin_cases j <;> simp [actualAngularParameters,q]
  constructor
  · ext j
    fin_cases j <;> simp [actualAngularParameters,q]
  · ext j
    fin_cases j <;> simp [actualAngularParameters,q]

theorem original_actual_angular_homotopy_three_true_columns
    (b:ℝ→SpaceModel) (r:ℝ→ℝ) (B:ContDiff ℝ ∞ b) (R:ContDiff ℝ ∞ r)
    (θ φ s:ℝ) :
    let f:=actualSphereHomotopyWrittenMap b r
    let z:=actualAngularParameters θ φ s
    let L:=actualSphereHomotopySpatialInclusion
    fderiv ℝ f z (eAxis 1)=L (r s • actualAngularThetaColumn θ φ)∧
    fderiv ℝ f z (eAxis 2)=L (r s • actualAngularPhiColumn θ φ)∧
    fderiv ℝ f z (eAxis 3)=L (deriv b s+(deriv r s) • angularDirection θ φ) := by
  intro f z L
  have F : HasFDerivAt f (fderiv ℝ f z) z:=
    ((original_actual_angular_homotopy_is_smooth b r B R).differentiable (by simp) z).hasFDerivAt
  have H := original_actual_coordinate_sphere_two_angular_derivatives θ φ
  have fe (i:Ix4) : HasDerivAt (fun t:ℝ=>f (z+t • eAxis i)) (fderiv ℝ f z (eAxis i)) 0 := by
    have q : HasDerivAt (fun t:ℝ=>z+t • eAxis i) (eAxis i) 0 := by
      have u := ((hasDerivAt_id (0:ℝ)).smul_const (eAxis i)).const_add z
      simpa only [id_eq,one_smul] using u
    have hz:z+(0:ℝ) • eAxis i=z:=by simp
    exact F.comp_hasDerivAt_of_eq 0 q hz.symm
  constructor
  · have V := (fe 1).congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun t=>(congrArg f (original_actual_angular_parameters_three_axis_shifts θ φ s t).1).symm))
    have g : HasDerivAt (fun t:ℝ=>θ+t) 1 0:=(hasDerivAt_id (0:ℝ)).const_add θ
    have d := H.1.scomp_of_eq 0 g (by simp)
    have A : HasDerivAt (fun t:ℝ=>b s+r s • angularDirection (θ+t) φ)
        (r s • actualAngularThetaColumn θ φ) 0:=by
      simpa only [Pi.smul_apply,Function.comp_apply,one_smul] using (d.const_smul (r s)).const_add (b s)
    have W := L.hasFDerivAt.comp_hasDerivAt 0 A
    exact V.unique W
  constructor
  · have V := (fe 2).congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun t=>(congrArg f (original_actual_angular_parameters_three_axis_shifts θ φ s t).2.1).symm))
    have g : HasDerivAt (fun t:ℝ=>φ+t) 1 0:=(hasDerivAt_id (0:ℝ)).const_add φ
    have d := H.2.scomp_of_eq 0 g (by simp)
    have A : HasDerivAt (fun t:ℝ=>b s+r s • angularDirection θ (φ+t))
        (r s • actualAngularPhiColumn θ φ) 0:=by
      simpa only [Pi.smul_apply,Function.comp_apply,one_smul] using (d.const_smul (r s)).const_add (b s)
    have W := L.hasFDerivAt.comp_hasDerivAt 0 A
    exact V.unique W
  · have V := (fe 3).congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun t=>(congrArg f (original_actual_angular_parameters_three_axis_shifts θ φ s t).2.2).symm))
    have B' := (B.differentiable (by simp) s).hasDerivAt
    have R' := (R.differentiable (by simp) s).hasDerivAt
    have g : HasDerivAt (fun t:ℝ=>s+t) 1 0:=(hasDerivAt_id (0:ℝ)).const_add s
    have A := (B'.add (R'.smul_const (angularDirection θ φ))).scomp_of_eq 0 g (by simp)
    have W := L.hasFDerivAt.comp_hasDerivAt 0 A
    apply V.unique
    have readMap : (fun t:ℝ=>f (actualAngularParameters θ φ (s+t))) =
        L ∘ (b + fun y=>r y • angularDirection θ φ) ∘ (fun t:ℝ=>s+t) := by
      funext t
      rfl
    rw [readMap]
    simpa only [one_smul] using W

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_angular_homotopy_is_smooth
#print axioms EMClassification.ConverseGlue.original_actual_angular_parameters_three_axis_shifts
#print axioms EMClassification.ConverseGlue.original_actual_angular_homotopy_three_true_columns
