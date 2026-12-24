import C30RTod5EveryActualStationaryMotionPreservesItsOwnMixedZeroScreenBetweenTheTrueReceivingAngularChartsEvenAtAnUnattainedCornerR3
import C30RTod5TheActualZeroDiagonalFlightOfAMixedPhysicalEndForcesItsOriginalTwoNormalAndMovingAngularTransportAtEveryRealTime

namespace EMClassification.Tod4
open Set Function Filter Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- The cap's intrinsic metric is read in exactly the same native angle
and from the very same physical zero section as the true stationary
clock. All real times preserve it; a virtual corner is never used
as a differentiable point of the original spacetime. -/
theorem c30rTod5_the_same_native_mixed_cap_gamma_is_preserved_by_its_very_own_actual_stationary_generator_all_times
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars Q I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)
    (mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(kp:0<κ)(ηp:0<η)
    (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (P:StationaryFlow C)
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y))) :
    letI:ChartedSpace Ω C:=W.charted
    ∀ (X:C30RTod5FixedNativePhysicalTerminalCapAngles C),
      (∀j y,mark y∈(A (mark j)).near→
        let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark j)).θ
        X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ y)).bilinearComp
          (mfderiv PC PC θ y) (mfderiv PC PC θ y))→
      (ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2)) →
      ∀t y (u v:Ω),
        let L:=mfderiv PC PC (P.eval t) y
        X.γ (P.eval t y) (L u) (L v)=X.γ y u v:=by
  letI:ChartedSpace Ω C:=W.charted
  letI:IsManifold PC ∞ C:=W.manifold
  intro X γread mp t y u v L
  let θ(j:C):OpenPartialHomeomorph C Ω:=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark j)).θ
  let U(j:C):Set C:=mark ⁻¹' (A (mark j)).near
  let V(j:C):Set Ω:=(θ j).symm ⁻¹' U j∩(θ j).target
  have uo(j:C):IsOpen (U j):=(A (mark j)).open_near.preimage mark.continuous
  have center(j:C):j∈U j:=(A (mark j)).center
  have reads(j:C):U j⊆(θ j).source ∧ ContMDiffOn PC PC ∞ (θ j) (U j) ∧
      ContMDiffOn PC PC ∞ (θ j).symm (V j):=
    c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
      N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark G κ (A (mark j)) event
  have vo(j:C):IsOpen (V j):=by
    change IsOpen ((θ j).symm ⁻¹' U j ∩ (θ j).target)
    rw [inter_comm]
    exact (θ j).continuousOn_symm.isOpen_inter_preimage (θ j).open_target (uo j)
  have θt(j:C):θ j j∈V j:=by
    refine ⟨?_,(θ j).map_source ((reads j).1 (center j))⟩
    change (θ j).symm (θ j j)∈U j
    rw [(θ j).left_inv ((reads j).1 (center j))]
    exact center j
  have fwd(j:C):MDifferentiableAt PC PC (θ j) j:=
    ((reads j).2.1.contMDiffAt ((uo j).mem_nhds (center j))).mdifferentiableAt (by simp)
  have inv(j:C):MDifferentiableAt PC PC (θ j).symm (θ j j):=
    ((reads j).2.2.contMDiffAt ((vo j).mem_nhds (θt j))).mdifferentiableAt (by simp)
  let z:=P.eval t y
  let σ:Ω→Ω:=θ z ∘ P.eval t ∘ (θ y).symm
  let J(y':C):Ω→L[ℝ]Ω:=mfderiv PC PC (θ y') y'
  have pp:MDifferentiableAt PC PC (P.eval t) y:=
    ((mp.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).mdifferentiableAt (by simp)
  have atY:(θ y).symm (θ y y)=y:=(θ y).left_inv ((reads y).1 (center y))
  have pθ:MDifferentiableAt PC PC (θ z∘P.eval t) y:=(fwd z).comp y pp
  have σm:MDifferentiableAt PC PC σ (θ y y):=(atY.symm ▸ pθ).comp (θ y y) (inv y)
  have σd:DifferentiableAt ℝ σ (θ y y):=σm.differentiableAt
  have same:σ ∘ θ y=ᶠ[𝓝 y] (θ z ∘ P.eval t:C→Ω):=
    ((uo y).eventually_mem (center y)).mono (fun w wy=>congrArg (θ z ∘ P.eval t) ((θ y).left_inv ((reads y).1 wy)))
  have chain(w:Ω):fderiv ℝ σ (θ y y) (J y w)=J z (L w):=by
    have c₁:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) y σm (fwd y) w
    have c₂:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) y (fwd z) pp w
    rw [same.mfderiv_eq,mfderiv_eq_fderiv] at c₁
    exact c₁.symm.trans c₂
  let act:K→K:=mark ∘ P.eval t ∘ mark.symm
  have ac:Continuous act:=mark.continuous.comp
    ((mp.comp (contMDiff_const.prodMk contMDiff_id)).continuous.comp mark.symm.continuous)
  have az:act (mark y)=mark z:=congrArg (mark ∘ P.eval t) (mark.symm_apply_apply y)
  have eqσ:σ=(A (mark z)).θ ∘ act ∘ (A (mark y)).θ.symm:=rfl
  have flightK:∀ p∈truePositiveNormalSquare η,∀m:K,
      clockedOriginalNormalMove κ t p∈truePositiveNormalSquare η→
      H.flow.eval t (G (p,m))=G (clockedOriginalNormalMove κ t p,act m):=by
    intro p pp m pm
    let G':Ω×C→M:=fun z=>G (z.1,mark z.2)
    have move:=c30rTod5_the_same_actual_diagonal_flight_produces_true_two_normal_stationary_transport_on_every_pair_of_positive_rooms
      H G' P κ η kp ηp flight t p pp (mark.symm m) pm
    simpa only [G',act,Function.comp_apply,mark.apply_symm_apply] using move
  have bnear:act (mark y)∈(A (mark z)).near:=az.symm ▸ (A (mark z)).center
  have g:=c30rTod5_the_actual_mixed_stationary_action_preserves_the_identical_zero_screen_under_its_true_moving_angular_jacobian
    H G κ t η ηp act ac flightK (A (mark y)) (A (mark z)) (mark y) (A (mark y)).center bnear
    (show DifferentiableAt ℝ ((A (mark z)).θ ∘ act ∘ (A (mark y)).θ.symm) ((A (mark y)).θ (mark y)) from eqσ ▸ σd)
    (J y u) (J y v)
  have eqg:c30rTod5GenuineMixedLimitingAngularGram (A (mark z)).g (θ z z)
      (fderiv ℝ σ (θ y y) (J y u)) (fderiv ℝ σ (θ y y) (J y v))=
      c30rTod5GenuineMixedLimitingAngularGram (A (mark y)).g (θ y y) (J y u) (J y v):=by
    have yy : θ y y=(A (mark y)).θ (mark y) := rfl
    have zz : θ z z=(A (mark z)).θ (mark z) := rfl
    rw [yy,zz]
    simpa only [az, ←eqσ] using g
  rw [show P.eval t y=z from rfl,γread z z (center z),γread y y (center y)]
  change c30rTod5GenuineMixedLimitingAngularGram (A (mark z)).g (θ z z) (J z (L u)) (J z (L v))=_
  rwa [chain u,chain v] at eqg
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_mixed_cap_gamma_is_preserved_by_its_very_own_actual_stationary_generator_all_times
