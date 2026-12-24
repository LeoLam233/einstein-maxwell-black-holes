
import C30RTod5BothRealAndDualMaxwellFormsOfTheSamePhysicalRoomAreClosedInTheActualNativeChartR8
import TOD4_HORIZONTAL_MAXWELL_DENSITY_DIVERGENCE_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- The true first jet of an actual time-affine transition is constant
under a stationary translation. A physical two-form stationary in its
own room therefore retains its clock constancy after the nonlinear
native pullback, including all mixed time-space entries. -/
theorem c30rTod5_the_actual_time_affine_pullback_of_the_same_two_form_retains_its_stationary_clock_germ
    (B : Cov2) (F : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (dom : Set SpaceTimeModel) (hF : ContDiffAt ℝ 2 F z)
    (time : ∀ (x : SpaceTimeModel) (t : ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (ins : ∀ᶠ y in 𝓝 z,F y∈dom)
    (stat : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>B y i j) dom) :
    ∀ᶠ a : ℝ in 𝓝 0,actualCoordinatePull F B (normChartLine z (eAxis 0) a)=
      actualCoordinatePull F B z := by
  let T := eAxis 0
  let L := normChartLine z T
  have d := hF.differentiableAt (by norm_num)
  have near : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ F y :=
    (hF.eventually (by norm_num)).mono (fun _ hy=>hy.differentiableAt (by norm_num))
  have l0 : Tendsto L (𝓝 (0:ℝ)) (𝓝 z) := by
    have c : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have C0 : ContinuousAt L (0:ℝ) := c.continuousAt
    have L0 : L 0=z := by simp only [L,normChartLine,zero_smul,add_zero]
    simpa only [L0] using C0.tendsto
  filter_upwards [l0.eventually ins,l0.eventually near] with a Ha Da
  have dA : fderiv ℝ F (L a)=fderiv ℝ F z := c30rTimeAffineJet F time z a d Da
  have J : actualChartJacobian F (L a)=actualChartJacobian F z := by
    ext i j
    rw [actual_axis_jacobian F (L a) Da i j,actual_axis_jacobian F z d i j,dA]
  have K : B (F (L a))=B (F z) := by
    have eq : F (L a)=F z+a • T := time z a
    rw [eq]
    ext i j
    exact stat i j a (F z) ins.self_of_nhds (eq ▸ Ha)
  unfold actualCoordinatePull
  rw [J,K]

/-- Do not flatten the actual graph: differentiate the physical flux
on the actual immersed graph. The vertical difference between the
graph leg and horizontal leg makes no contribution because the
actual gauge is stationary in that direction. -/
theorem c30rTod5_the_closed_native_Maxwell_form_pays_the_actual_graph_cyclic_flux
    (B : Cov2) (I : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (T Y : SpaceTimeModel) (E : Ix3→SpaceTimeModel→SpaceTimeModel)
    (Ω : Ix3→Ix3→ℝ) (hI : DifferentiableAt ℝ I x)
    (hB : C30RTod5TrueClosedChartTwoAt B (I x))
    (BdT : fderiv ℝ (chartB B) (I x) T=0)
    (dE : ∀ i,DifferentiableAt ℝ (E i) (I x))
    (EdT : ∀ i,fderiv ℝ (E i) (I x) T=0)
    (lift : ∀ i,∃ c : ℝ, E i (I x)=fderiv ℝ I x (horizontalSpatialAxis i)+c • T)
    (br : ∀ i j,chartTrueFieldBracket (E i) (E j) (I x)=Ω i j • Y) :
    let U := fun y i=>chartB B (I y) (E (horizontalCyclicFirst i) (I y))
      (E (horizontalCyclicSecond i) (I y))
    (∑ i : Ix3,fderiv ℝ (fun y=>U y i) x (horizontalSpatialAxis i)) =
      ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*
        chartB B (I x) Y (E i (I x)) := by
  intro U
  let z := I x
  let V := fun (i j : Ix3) y=>chartB B y (E i y) (E j y)
  have vd (i j : Ix3) : DifferentiableAt ℝ (V i j) z :=
    (hB.regular.clm_apply (dE i)).clm_apply (dE j)
  have zero (i j : Ix3) : fderiv ℝ (V i j) z T=0 := by
    have h := actualMovingTwo_pair_derivative B z T (E i) (E j) hB.regular (dE i) (dE j)
    change fderiv ℝ (V i j) z T=_ at h
    rw [BdT,EdT i,EdT j] at h
    simpa only [ContinuousLinearMap.zero_apply,map_zero,add_zero] using h
  have chain (i j k : Ix3) :
      fderiv ℝ ((V j k)∘I) x (horizontalSpatialAxis i)=
        chartFieldPairDeriv B (E i) (E j) (E k) z := by
    rw [((vd j k).hasFDerivAt.comp x hI.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    obtain ⟨c,e⟩ := lift i
    change fderiv ℝ (V j k) z (fderiv ℝ I x (horizontalSpatialAxis i))=
      fderiv ℝ (V j k) z (E i z)
    rw [e,map_add,map_smul,zero j k,smul_zero,add_zero]
  have final := actualMovingTwo_horizontal_source B z Y (E 0) (E 1) (E 2)
    hB.regular (dE 0) (dE 1) (dE 2) hB.closed hB.alternating
    (Ω 1 2) (Ω 2 0) (Ω 0 1) (br 0 1) (br 1 2) (br 2 0)
  have s (i : Ix3) :
      fderiv ℝ (fun y=>U y i) x (horizontalSpatialAxis i) =
        chartFieldPairDeriv B (E i) (E (horizontalCyclicFirst i)) (E (horizontalCyclicSecond i)) z :=
    chain i _ _
  simpa [s,Fin.sum_univ_three,horizontalCyclicFirst,horizontalCyclicSecond,add_assoc] using final

#print axioms c30rTod5_the_actual_time_affine_pullback_of_the_same_two_form_retains_its_stationary_clock_germ
#print axioms c30rTod5_the_closed_native_Maxwell_form_pays_the_actual_graph_cyclic_flux
end
end EMClassification.Tod4
