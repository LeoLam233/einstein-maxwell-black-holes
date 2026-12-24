import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_NATIVE_STATIONARY_ROOM_RETAINS_THE_ORIGINAL_FOUR_DIMENSIONAL_ELECTROVAC_TENSORS_WHILE_ITS_OWN_NORMAL_QUOTIE_HB8D367A95A_M102
import TOD2_FORWARD_KN_ACTUAL_THE_SMOOTH_INVERSE_OF_THE_PREFERRED_TRUE_HORIZONTAL_NORMAL_CHART_IS_SMOOTH_ON_ONE_FIXED_FULL_POSITIVE_JACOBIAN_TARGET_N_H177A9AF1B5_M100
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic PairedGeometry SpinClifford SpatialChartCovariance
open scoped Matrix BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_smooth_spatial_reparametrization_of_a_stationary_horizontal_frame_is_itself_smooth_and_still_commutes_with_the_actual_original_Killing_generator_on_the_whole_germ
    (π:E→L[ℝ]SpaceModel) (T:E) (proj:π T=0) (f g:SpaceModel→SpaceModel) (fs:ContDiff ℝ ∞ f)
    (x:E) (gs:ContDiffAt ℝ ∞ g (π x)) (e:Ix3→E→E) (es:∀i,ContDiffAt ℝ ∞ (e i) x)
    (br:∀i,chartTrueFieldBracket (fun _=>T) (e i) x=0):
    let σ:=g∘π
    let J:=actualSpatialJacobian f
    let C:=fun a i:Ix3=>fun z:E=>J (σ z) a i
    let W:=knActualHorizontalBasisChange e C
    ContDiffAt ℝ ∞ σ x ∧ (∀a i,ContDiffAt ℝ ∞ (C a i) x) ∧
      (∀a i,fderiv ℝ (C a i) x T=0) ∧ (∀i,ContDiffAt ℝ ∞ (W i) x) ∧
      ∀i,chartTrueFieldBracket (fun _=>T) (W i) x=0:=by
  intro σ J C W
  have ss:ContDiffAt ℝ ∞ σ x:=gs.comp x π.contDiff.contDiffAt
  have zs:fderiv ℝ σ x T=0:=by
    rw [((gs.differentiableAt (by simp)).hasFDerivAt.comp x π.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,proj,map_zero]
  have sm(a i:Ix3):ContDiffAt ℝ ∞ (fun y=>J y a i) (σ x):=by
    let L: (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have val:(fun y=>J y a i)=(fun y=>L (fderiv ℝ f y)):=funext (fun y=>actual_spatial_transfer_axis _ a i)
    rw [val]
    exact L.contDiff.contDiffAt.comp _ (fs.contDiffAt.fderiv_right (m:=∞) (by simp))
  have cs(a i:Ix3):ContDiffAt ℝ ∞ (C a i) x:=(sm a i).comp x ss
  have cz(a i:Ix3):fderiv ℝ (C a i) x T=0:=by
    have jet:=((sm a i).differentiableAt (by simp)).hasFDerivAt.comp x ((ss.differentiableAt (by simp)).hasFDerivAt)
    change fderiv ℝ ((fun y=>J y a i)∘σ) x T=0
    rw [jet.fderiv];simp only [ContinuousLinearMap.comp_apply,zs,map_zero]
  have ez(i:Ix3):fderiv ℝ (e i) x T=0:=by
    have h:=br i
    simpa only [chartTrueFieldBracket,(hasFDerivAt_const (𝕜:=ℝ) T x).fderiv,_root_.zero_apply,sub_zero] using h
  refine ⟨ss,cs,cz,?_,?_⟩
  · intro i
    change ContDiffAt ℝ ∞ (fun z=>∑a:Ix3,C a i z • e a z) x
    apply ContDiffAt.sum
    intro a _
    exact (cs a i).smul (es a)
  · intro i
    have val:=kn_actual_moving_horizontal_basis_change_derivative_reads_both_the_true_moving_frame_and_the_finite_change_matrix e C x
      (fun a=>(es a).differentiableAt (by simp)) (fun a j=>(cs a j).differentiableAt (by simp)) i T
    change fderiv ℝ (W i) x T-fderiv ℝ (fun _:E=>T) x (W i x)=0
    rw [val,(hasFDerivAt_const (𝕜:=ℝ) T x).fderiv]
    simp only [_root_.zero_apply,sub_zero,cz,ez,zero_smul,smul_zero,Finset.sum_const_zero,add_zero]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_smooth_spatial_reparametrization_of_a_stationary_horizontal_frame_is_itself_smooth_and_still_commutes_with_the_actual_original_Killing_generator_on_the_whole_germ
