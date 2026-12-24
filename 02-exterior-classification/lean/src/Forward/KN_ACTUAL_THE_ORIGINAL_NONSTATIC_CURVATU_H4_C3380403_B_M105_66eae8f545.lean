import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PHASED_ELECTROVAC_AND_ITS_OWN_STATIONARY_FRAME_SUPPLY_THE_ENTIRE_NONSTATIC_DYONIC_GAUSS_CURVATURE_FORMULA_WITHOUT_ASSUMED_KILLING_SHEAR_OR_STRESS_ROWS_M101
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONLINEAR_HORIZONTAL_NORMAL_FRAME_OWNS_ITS_GAUSS_SPLITTING_ITS_SMOOTH_MEASURED_NORMAL_ROW_AND_ITS_ANTISYMMETRIC_SHAPE_FROM_THE_SINGLE_TRUE_VERTICAL_BRACKET_M102
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_SMOOTH_SPATIAL_METRIC_IN_ITS_OWN_NORMAL_CHART_PAYS_THE_ENTIRE_ZERO_CONNECTION_AT_THE_BASEPOINT_AND_THE_REAL_JE_H8DEB7D604E_M103
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_NONLINEAR_NORMAL_QUOTIENT_OF_THE_ORIGINAL_HORIZONTAL_FRAME_SUPPLIES_THE_GAUSS_VALUE_AND_FULL_SPACETIME_FIRST_JET_OF_ITS_ACTUAL_PROJECTED_CONNECTION_M99
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 KNConverse PairedGeometry SpinClifford StationaryRicci StationaryRotation StationaryTransform SwitchedFlux SpinCompactness
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_only_the_original_Ernst_room_its_native_positive_horizontal_Gram_original_shift_and_curvature_and_genuine_unit_normal_pay_the_entire_nonstatic_dyonic_Gauss_scalar_in_the_same_true_normal_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F₀ H₀:E→Two) (input:ActualOriginalRotationChart Ω g Er Φ F₀ H₀)
    (safe:∀z∈Ω,0<1+g z 0 0) (W:CanonicalRotationPrimitive Ω (originalU Er) H₀)
    (V:Set E) (oV:IsOpen V) (sub:V⊆Ω) (x:E) (hx:x∈V)
    (U₃:Set SpaceModel) (o₃:IsOpen U₃) (h:SpatialCov2) (σ:E→SpaceModel) (e:Ix3→E→E) (n:E→E)
    (X c:SpaceModel→V3) (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) U₃)
    (sy:∀y∈U₃,∀i j,h y i j=h y j i) (po:∀y∈U₃,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ds:∀w∈V,DifferentiableAt ℝ σ w) (maps:∀w∈V,σ w∈U₃) (sm:∀w∈V,∀i,ContDiffAt ℝ (1+1) (e i) w)
    (sn:∀w∈V,DifferentiableAt ℝ n w) (ax:∀w∈V,∀i,fderiv ℝ σ w (e i w)=endUnitAxis i)
    (one:h (σ x)=1) (flat:∀d i j,normCutSpatialPartial (fun y=>h y i j) (σ x) d=0)
    (dx:∀i,DifferentiableAt ℝ (fun y=>X y i) (σ x)) (dc:∀i,DifferentiableAt ℝ (fun y=>c y i) (σ x)):
    let U:=originalU Er
    let t:=Real.pi/2
    let G:=registeredAngleMetric g U W.angle t
    let Z₁:=registeredAngleFirst U Φ F₀ H₀ W.angle t
    let Z₂:=registeredAngleSecond U H₀ W.angle t
    let F:=readRealTwo Z₂
    let F₁:=readRealTwo Z₁
    let Y:=fun _:E=>eAxis 0
    let q:=writtenAngleQFirst (U x) (Φ x) t
    let z:=writtenAngleQSecond (U x) t
    let N:= -chartB G x (n x) (Y x)
    let A:=knActualNonlinearAmbientNormalShapeRow G e n
    let K:M3:=fun i j=>(A i j x+A j i x)/2
    (∀w∈V,chartB G w (n w) (n w)= -1) →
    (∀w∈V,∀i,chartB G w (n w) (e i w)=0) →
    (∀w∈V,∀i j,chartB G w (e i w) (e j w)=h (σ w) i j) →
    (∀w∈V,∀i,chartB G w (Y w) (e i w)=(h (σ w) *ᵥ X (σ w)) i) →
    (∀w∈V,∀i j,chartTrueFieldBracket (e i) (e j) w=(actualHorizontalChartDensity h (σ w) • horizontalCurvatureMatrix (c (σ w))) i j • Y w) →
    (∀i,chartTrueFieldBracket Y (e i) x=0) →
    let J:=(normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    0<J.det →
    let eR(B:Cov2):=sameNormalElectric (J.transpose*B x*J)
    let bR(B:Cov2):=sameNormalElectric (J.transpose*physicalPointDual (G x) (B x) 1*J)
    actualHorizontalIntrinsicScalar h (σ x)/2=
      sq3 (eR F)+sq3 (bR F)+(sq3 (eR F₁)+sq3 (bR F₁))+
      (matrixSq K-(∑ i:Ix3,K i i)^2)/2-
      actualHorizontalIntrinsicDivergence h (fun y=>cross3 (X y) (c y)) (σ x)-
      (N^2*sq3 (c (σ x))+(dot3 (X (σ x)) (c (σ x)))^2)/4+
      dot3 (c (σ x)) (z.re • bR F+qRaw q.re q.im (eR F₁) (bR F₁)-z.im • eR F):=by
  intro U t G Z₁ Z₂ F F₁ Y q z N A K unit perp gram shift br stat J plus
  let P:=knActualNonlinearPhysicalRaisedHorizontalConnection G e h σ
  have loc:=kn_actual_the_local_electrovac_representative_of_any_true_primitive_on_the_same_regular_original_Ernst_room_already_has_its_smooth_Lorentz_metric_and_actual_Levi_Civita_connection_at_every_native_point Ω g Er Φ F₀ H₀ input safe W
  have conn(w:E) (hw:w∈V):MetricConnectionAt G w:=loc.2.2.2 w (sub hw)
  have hu(w:E) (hw:w∈V):IsUnit (h (σ w)).det:=actual_native_spin_h_det_unit (h (σ w)) (sy _ (maps w hw)) (po _ (maps w hw))
  have geom:=kn_actual_the_nonlinear_normal_quotient_frame_of_a_true_original_horizontal_section_owns_its_full_Gauss_splitting_and_the_actual_differential_and_antisymmetric_part_of_its_normal_shape_from_the_same_metric_orthogonality_and_vertical_bracket V oV G e n Y σ h conn sm sn ax unit perp gram hu
  have ns:=kn_actual_the_same_normal_spatial_h_and_original_shift_and_curvature_give_the_zero_Levi_Civita_value_on_any_pair_and_the_genuine_entire_first_jets_of_Gamma_and_horizontal_contorsion_without_a_constant_metric_germ U₃ o₃ h X c hs sy po (σ x) (maps x hx) flat dx dc
  have dG(i j k:Ix3):DifferentiableAt ℝ (actualHorizontalSpatialGammaSlots h i j k) (σ x):=
    ((actual_native_spin_Gamma_smooth U₃ o₃ h hs sy po i k j).contDiffAt (o₃.mem_nhds (maps x hx))).differentiableAt (by simp)
  have jets:=kn_actual_the_first_differential_and_value_of_the_actual_projected_connection_in_a_genuine_normal_nonlinear_quotient_chart_come_from_the_same_horizontal_Einstein_Maxwell_room V oV G e Y σ U₃ o₃ h X c hs sy po ds maps conn (fun w hw i=>(sm w hw i).differentiableAt (by decide)) ax gram shift br x hx one flat dx dc dG
  have bracket(i j:Ix3):chartTrueFieldBracket (e i) (e j) x=horizontalCurvatureMatrix (c (σ x)) i j • Y x:=by
    simpa [actualHorizontalChartDensity,one] using br x hx i j
  have ny:chartB G x (n x) (Y x)= -N:=by dsimp [N];ring
  have shape:=geom.2.2 x hx N (horizontalCurvatureMatrix (c (σ x))) ny bracket
  have ortho(i j:Ix4):chartB G x (actualHorizontalGaussFullFrame e n x i) (actualHorizontalGaussFullFrame e n x j)=normDFrame i j:=by
    have pair(a b:Ix3):chartB G x (e a x) (e b x)=(1:SpinRealMatrix) a b:=by rw [gram x hx,one]
    have rev(a:Ix3):chartB G x (e a x) (n x)=0:=((conn x hx).symm _ _).trans (perp x hx a)
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    · exact unit x hx
    · exact perp x hx b
    · exact rev a
    · calc
        _=(1:SpinRealMatrix) a b:=pair a b
        _=normDFrame a.succ b.succ:=by fin_cases a <;> fin_cases b <;> rfl
  exact kn_actual_in_one_genuine_original_Ernst_room_the_real_native_scalar_curvature_before_rigidity_already_reads_the_whole_stress_and_rotating_Killing_shear_from_its_two_own_Maxwell_fields Ω g Er Φ F₀ H₀ input safe W x (sub hx) h σ e n P A X c K N (ds x hx) (sm x hx) bracket
    (fun i j=>Filter.mem_of_superset (oV.mem_nhds hx) (fun y hy=>geom.1 y hy i j)) ortho (fun i j k=>(jets i j k).2.1)
    (fun i j=>(geom.2.1 x hx i j).2) (sn x hx) (fun i j=>(geom.2.1 x hx i j).1)
    shape.1 shape.2 one ns.1 (ax x hx) ns.2.1 ns.2.2 (fun i j k=>(jets i j k).1)
    (fun i j k=>(jets i j k).2.2) stat plus
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_only_the_original_Ernst_room_its_native_positive_horizontal_Gram_original_shift_and_curvature_and_genuine_unit_normal_pay_the_entire_nonstatic_dyonic_Gauss_scalar_in_the_same_true_normal_chart
