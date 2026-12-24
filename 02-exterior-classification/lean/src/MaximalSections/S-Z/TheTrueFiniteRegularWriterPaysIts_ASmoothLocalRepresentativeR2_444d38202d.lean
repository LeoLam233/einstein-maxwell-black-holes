import C30RTod5OneActualMovingEndWriterOfTheSameUncutOldSectionInheritsItsOwnMaximalEquationAndFutureNormalInAnyPositiveMetricUnitsR2
import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace EMClassification.Tod4
open Set Filter Metric Function TopologicalSpace ClassificationInput C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.Recovery
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- The constant linear normal recut transports the actual two boost
legs and the untouched angular velocity. On its positive physical
open domain it is the same metric and Killing field, not a substitute
for a missing spacetime corner. -/
theorem c30rTod5_the_actual_regular_finite_writer_has_its_own_physical_tensor_and_full_original_Killing_derivative_after_the_same_null_relabel
    (X:E→M)(K:E→E)(U:Set E)(μ ν κ:ℝ)
    (ks:ContDiffOn ℝ ∞ K U)
    (kl:∀w∈U,K w 0=κ*w 0 ∧ K w 1= -(κ*w 1))
    (raw:∀w∈U,0<w 0→0<w 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X w ∧ X w∈H.outside ∧
      mfderiv NativeSpaceTimeModel STModel X w (K w)=H.T (X w)):
    let R:=c30rTod6PhysicalNullRelabel μ ν
    let Y:=X∘R
    let T:=fun z:E=>c30rTod6TrueRegularBoostField κ ((K (R z)) 2,(K (R z)) 3) z
    ContDiffOn ℝ ∞ T (R ⁻¹' U) ∧
    (∀z,T z 0=κ*z 1 ∧ T z 1=κ*z 0) ∧
    (∀z∈R ⁻¹' U,0<R z 0→0<R z 1→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ Y z ∧ Y z∈H.outside ∧
      actualCoordinatePull R (restMassActualNativeSpacetimeTensorPull X H.g) z=
        restMassActualNativeSpacetimeTensorPull Y H.g z ∧
      mfderiv NativeSpaceTimeModel STModel Y z (T z)=H.T (Y z)):=by
  intro R Y T
  have c(i:Ix4):ContDiff ℝ ∞ (fun z:E=>z i):=(axisRead i).contDiff
  have kr:ContDiffOn ℝ ∞ (K∘R) (R ⁻¹' U):=ks.comp R.contDiff.contDiffOn (fun _ m=>m)
  have tc:ContDiffOn ℝ ∞ T (R ⁻¹' U):=by
    change ContDiffOn ℝ ∞ (fun z:E=>(κ*z 1)•eAxis 0+(κ*z 0)•eAxis 1+
      (K∘R) z 2 • eAxis 2+(K∘R) z 3 • eAxis 3) (R ⁻¹' U)
    exact ((((contDiffOn_const.mul (c 1).contDiffOn).smul contDiffOn_const).add
      ((contDiffOn_const.mul (c 0).contDiffOn).smul contDiffOn_const)).add
      (((c 2).comp_contDiffOn kr).smul contDiffOn_const)).add
      (((c 3).comp_contDiffOn kr).smul contDiffOn_const)
  refine ⟨tc,fun z=>by simp [T,c30rTod6TrueRegularBoostField,eAxis],?_⟩
  intro z zh z₀ z₁
  obtain ⟨xs,out,push⟩:=raw (R z) zh z₀ z₁
  have rc:ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ R z:=
    R.contDiff.contMDiff.contMDiffAt
  have yd:ContMDiffAt NativeSpaceTimeModel STModel ∞ Y z:=xs.comp z rc
  have same:restMassActualNativeSpacetimeTensorPull Y H.g z=
    actualCoordinatePull R (restMassActualNativeSpacetimeTensorPull X H.g) z:=
    the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
      X Y H.g R z R.differentiableAt (xs.mdifferentiableAt (by simp)) (Eventually.of_forall fun _=>rfl)
  refine ⟨yd,out,same.symm,?_⟩
  have v:R (T z)=K (R z):=by
    apply PiLp.ext
    intro i
    have a:K (R z) 0=κ*R z 0:=(kl _ zh).1
    have b:K (R z) 1= -(κ*R z 1):=(kl _ zh).2
    fin_cases i <;> simp [R,T,c30rTod6PhysicalNullRelabel,c30rTod6TrueRegularBoostField,
      eAxis,axisRead,ContinuousLinearMap.smulRight_apply] at a b ⊢ <;> first | linarith | ring
  have dR:mfderiv NativeSpaceTimeModel NativeSpaceTimeModel R z=R:=by
    rw [mfderiv_eq_fderiv,R.fderiv]
  change mfderiv NativeSpaceTimeModel STModel (X∘R) z (T z)=H.T (X (R z))
  rw [mfderiv_comp z (xs.mdifferentiableAt (by simp)) (rc.mdifferentiableAt (by simp)),dR]
  exact (congrArg (mfderiv NativeSpaceTimeModel STModel X (R z)) v).trans push

/-- Only the germ of the physical stationary vector enters the finite
trace. Its normal boost is kept exactly; only the two angular legs
are cut off outside their real smooth neighborhood. -/
theorem c30rTod5_the_true_local_finite_stationary_vector_has_one_smooth_representative_with_identical_boost_legs_globally
    (T₀:E→E)(O:Set E)(Oo:IsOpen O)(p:E)(pO:p∈O)(κ:ℝ)
    (ts:ContDiffOn ℝ ∞ T₀ O)
    (legs:∀z∈O,T₀ z 0=κ*z 1 ∧ T₀ z 1=κ*z 0):
    ∃T:E→E,ContDiff ℝ ∞ T ∧ (∀z,T z 0=κ*z 1 ∧ T z 1=κ*z 0) ∧
      ∃W:Set E,IsOpen W ∧ p∈W ∧ W⊆O ∧ EqOn T T₀ W:=by
  obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp (Oo.mem_nhds pO)
  let f:ContDiffBump p:=⟨r/4,r/2,by positivity,by linarith⟩
  let B:=c30rTod6TrueRegularBoostField κ ((0:ℝ),(0:ℝ))
  have c(i:Ix4):ContDiff ℝ ∞ (fun z:E=>z i):=(axisRead i).contDiff
  have bc:ContDiff ℝ ∞ B:=by
    change ContDiff ℝ ∞ (fun z:E=>(κ*z 1)•eAxis 0+(κ*z 0)•eAxis 1+(0:ℝ)•eAxis 2+(0:ℝ)•eAxis 3)
    exact ((((contDiff_const.mul (c 1)).smul contDiff_const).add ((contDiff_const.mul (c 0)).smul contDiff_const)).add contDiff_const).add contDiff_const
  let T:=fun z:E=>B z+f z • (T₀ z-B z)
  have bOut:closedBall p f.rOut⊆O:=fun z hz=>inc (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self rp)))
  refine ⟨T,contDiff_iff_contDiffAt.mpr ?_,?_,ball p f.rIn,isOpen_ball,
    mem_ball_self f.rIn_pos,fun z hz=>bOut (mem_closedBall.mpr ((mem_ball.mp hz).le.trans f.rIn_lt_rOut.le)),?_⟩
  · intro z
    by_cases hz:z∈O
    · exact bc.contDiffAt.add (f.contDiffAt.smul ((ts.contDiffAt (Oo.mem_nhds hz)).sub bc.contDiffAt))
    · have outside:z∈(closedBall p f.rOut)ᶜ:=fun i=>hz (bOut i)
      have eq:T=ᶠ[𝓝 z]B:=by
        filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem outside] with x xx
        have fx:f x=0:=f.zero_of_le_dist (le_of_not_ge (show ¬dist x p≤f.rOut from xx))
        simp [T,fx]
      exact bc.contDiffAt.congr_of_eventuallyEq eq
  · intro z
    by_cases hz:z∈O
    · obtain ⟨u,v⟩:=legs z hz
      simp [T,B,c30rTod6TrueRegularBoostField,eAxis,u,v]
    · have fx:f z=0:=f.zero_of_le_dist (le_of_not_ge (fun a=>hz (bOut (mem_closedBall.mpr a))))
      simp [T,fx,B,c30rTod6TrueRegularBoostField,eAxis]
  · intro z hz
    have fx:=f.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp only [T,fx,one_smul]
    abel

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_regular_finite_writer_has_its_own_physical_tensor_and_full_original_Killing_derivative_after_the_same_null_relabel
#print axioms EMClassification.Tod4.c30rTod5_the_true_local_finite_stationary_vector_has_one_smooth_representative_with_identical_boost_legs_globally
