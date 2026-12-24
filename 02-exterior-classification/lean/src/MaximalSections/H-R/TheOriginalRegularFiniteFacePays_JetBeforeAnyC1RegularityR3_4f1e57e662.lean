import C30RTod5TheLiteralOddFaceGraphHasItsOriginalNormalOnlyAndStrictlySubunitCentralSlopeWithoutAssumingDifferentiabilityAtTheFaceR2
import C30RTod5TheOriginalTwoRatioRindlerScreenPaysTheExactLogRadialClockSquareBeforeChoosingAnyAngularBufferR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ang" => (ℝ×ℝ)
local notation "Bilin" => (Ang→L[ℝ]Ang→L[ℝ]ℝ)

/-- Read the true central pressure of the actual signed finite graph
at its original regular face. The normal velocity is its own weakly
defined jet; no smoothness of the graph on the face is presumed. -/
theorem c30rTod5_the_true_reflected_face_jet_pays_its_strict_pressure_from_its_own_linear_height_trace_and_original_normal_screen
    (u:SpaceModel→ℝ)(q:SpaceModel)(q0:q 0=0)
    (G:Cov2)(γ:Bilin)(L k:ℝ)(lp:0<L)(kp:0≤k)(kt:k<1)
    (sy:∀z w:Ang,γ z w=γ w z)(po:∀z:Ang,z≠0→0<γ z z)
    (trace:∀ᶠ x in 𝓝 q,|u x|≤k*|x 0|)
    (read:G (actualAxisRepack.symm (0,q))=actualUnequalRindlerStaticFourGram L 1 1 1 1 γ):
    let J:=actualGraphFullJetDisplay u q
    let a:=fderiv ℝ u q (endUnitAxis 0)
    u q=0 ∧ |a|≤k ∧
    actualGraphNativeFullJetPressure G J=(1-a^2)/L ∧
    0<(1-k^2)/L ∧ (1-k^2)/L≤actualGraphNativeFullJetPressure G J:=by
  intro J a
  obtain ⟨u0,bound⟩:=
    c30rTod5_the_actual_odd_regular_faces_own_linear_trapping_pays_its_actual_written_slope_at_the_original_zero_plane
      u q q0 k kp trace
  have slot (i:Ix3):(endUnitAxis i) 0=if i=0 then 1 else 0:=by
    rw [endUnitAxis_basis]
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,eq_comm]
  have A:|a|≤k:=by simpa [a,slot] using bound (endUnitAxis 0)
  have zero (i:Ix3) (h:i≠0):fderiv ℝ u q (endUnitAxis i)=0:=by
    have f:=bound (endUnitAxis i)
    rw [slot,if_neg h,abs_zero,mul_zero] at f
    exact abs_eq_zero.mp (le_antisymm f (abs_nonneg _))
  let M:=actualUnequalRindlerStaticFourGram L 1 1 1 1 γ
  let x:=actualGraphNativeFullJetEvent J
  have xeq:x=actualAxisRepack.symm (0,q):=by
    change actualAxisRepack.symm (u q,q)=_
    rw [u0]
  have m:G x=M:=by rw [xeq];exact read
  have ms:M.transpose=M:=by
    ext i j;fin_cases i<;>fin_cases j<;>first | rfl | exact sy _ _
  have si:((G x)⁻¹).transpose=(G x)⁻¹:=by rw [m,Matrix.transpose_nonsing_inv,ms]
  have jet (i:Ix3):J.2.2 i=fderiv ℝ u q (endUnitAxis i):=by
    rw [endUnitAxis_basis]
    rfl
  have C:actualFillingTimeGraphConormal (fun i=>J.2.2 i)= (![1,-a,0,0]:Ix4→ℝ):=by
    funext i
    fin_cases i
    · rfl
    · change -(J.2.2 0)= -a
      rw [jet]
    · change -(J.2.2 1)=0
      rw [jet,zero 1 (by decide),neg_zero]
    · change -(J.2.2 2)=0
      rw [jet,zero 2 (by decide),neg_zero]
  have Gp:actualGraphNativeFullJetPressure G J=(1-a^2)/L:=by
    change stationaryGraphPressure G (fun _ i=>J.2.2 i) x=_
    rw [actualFilling_true_pressure_same_full_conormal_quadratic G _ x si,C,m]
    have H:=c30rTod5_the_same_true_rindler_normal_plane_pays_the_exact_radial_comparison_clock_before_any_choice_of_angular_aperture
      γ sy po L 1 1 1 1 (-a) lp zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    simpa [M] using H.2.1
  have K₂:k^2<1:=by nlinarith only [sq_nonneg (1-k),mul_pos (sub_pos.mpr kt) (add_pos_of_nonneg_of_pos kp zero_lt_one)]
  have A₂:a^2≤k^2:=by nlinarith only [sq_abs a,mul_nonneg (sub_nonneg.mpr A) (add_nonneg kp (abs_nonneg a))]
  exact ⟨u0,A,Gp,div_pos (sub_pos.mpr K₂) lp,(by rw [Gp]; exact div_le_div_of_nonneg_right (sub_le_sub_left A₂ 1) lp.le)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_true_reflected_face_jet_pays_its_strict_pressure_from_its_own_linear_height_trace_and_original_normal_screen
