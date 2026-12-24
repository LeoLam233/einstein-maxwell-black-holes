import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_STATIONARY_SPACETIME_OWNS_THE_UNINTEGRATED_CURVATURE_AND_PAIRED_ELECTRIC_FLUX_AS_TWO_GLOBAL_TENSORS_USING__H0B7320BB59_M99
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_retained_Faraday_and_Komar_inputs_force_full_spacetime_antisymmetry_of_both_transformed_two_forms_and_the_unintegrated_curvature_and_paired_electric_currents_before_any_cost_vanishes
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ) (x:M):
    let A:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ x
    let B:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ x
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x
    ∀v w:E,A.1 v w= -A.1 w v ∧ A.2 v w= -A.2 w v ∧ B.1 v w= -B.1 w v ∧ B.2 v w= -B.2 w v ∧ R.1 v w= -R.1 w v ∧ R.2 v w= -R.2 w v:=by
  intro A B R
  let Good:=fun P:ChartBilinear×ChartBilinear=>∀u:E,P.1 u u=0 ∧ P.2 u u=0
  have rank(S T:ChartBilinear) (L:E→L[ℝ]E) (c:ℂ)
      (s:∀u:E,S u u=0) (t:∀u:E,T u u=0):
      Good (knActualBilinearComplexRankReal S T L c,knActualBilinearComplexRankImag S T L c):=by
    intro u
    change c.re*S (L u) (L u)-c.im*T (L u) (L u)=0 ∧ c.im*S (L u) (L u)+c.re*T (L u) (L u)=0
    rw [s,t]
    simp
  let α:=D.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
  let a:=fun z=>α*D.electric z
  let b:=fun z=>α*D.magnetic z
  let KR:=knActualPhysicalCorrectedRealTwo H' o a b x
  let KI:=actualCorrectedTwistTwo H' o a b x
  have kr:∀u:E,KR u u=0:=by
    intro u
    have ku:actualOriginalKillingTensor H' x u u=0:=by
      exact (actualExteriorOne_eval (fun z=>H'.g z (H'.T z)) x u u).trans (sub_self _)
    change actualOriginalKillingTensor H' x u u-2*(a x*H'.F x u u+b x*actualOrientedDual o H'.g H'.F x u u)=0
    rw [ku,H'.F_alt x u,actualOrientedDual_isAlternating o H'.g H'.F x u]
    ring
  have ki:∀u:E,KI u u=0:=fun u=>actualCorrectedTwistTwo_alternating H' o a b x u
  have second:Good B:=rank KR KI _ _ kr ki
  let F:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let J:=actualOrientedDual D.orientation H.g F
  let U:=fun z=>(1-knActualRawPhysicalMarkedErnst H D z)/2
  let P:=knActualComplexPhysicalHorizontalRankAt H D σ F J (fun z=>star (U z)) x
  have diagF:∀u:E,F x u u=0:=by
    intro u
    change Real.cos θ*H.F x u u+(-Real.sin θ)*actualOrientedDual D.orientation H.g H.F x u u=0
    rw [H.F_alt x u,actualOrientedDual_isAlternating D.orientation H.g H.F x u]
    ring
  have px:Good P:=rank (F x) (J x) _ _ diagF (actualOrientedDual_isAlternating D.orientation H.g F x)
  let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D x
  have first:Good A:=by
    intro u
    change P.1 u u+(-φ).re*B.1 u u-(-φ).im*B.2 u u=0 ∧ P.2 u u+(-φ).im*B.1 u u+(-φ).re*B.2 u u=0
    rw [(px u).1,(px u).2,(second u).1,(second u).2]
    simp
  let T:=α • H.T x
  let m:=(1+H.g x T T)/(2*Complex.normSq (U x))
  let q:=writtenAngleQFirst (U x) φ (Real.pi/2)
  let β:=(writtenAngleQSecond (U x) (Real.pi/2)).im
  have resp:Good R:=by
    intro u
    have cv:R.1 u u=0:=by
      change (-m⁻¹)*(B.1 u u+q.re*A.1 u u+q.im*A.2 u u)=0
      rw [(second u).1,(first u).1,(first u).2]
      ring
    refine ⟨cv,?_⟩
    change B.2 u u-(β/2)*R.1 u u=0
    rw [(second u).2,cv]
    ring
  have skew(C:ChartBilinear) (h:∀u:E,C u u=0) (v w:E):C v w= -C w v:=by
    have z:=h (v+w)
    simp only [map_add,_root_.add_apply,h] at z
    linarith
  intro v w
  exact ⟨skew _ (fun u=>(first u).1) v w,skew _ (fun u=>(first u).2) v w,
    skew _ (fun u=>(second u).1) v w,skew _ (fun u=>(second u).2) v w,
    skew _ (fun u=>(resp u).1) v w,skew _ (fun u=>(resp u).2) v w⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_retained_Faraday_and_Komar_inputs_force_full_spacetime_antisymmetry_of_both_transformed_two_forms_and_the_unintegrated_curvature_and_paired_electric_currents_before_any_cost_vanishes
