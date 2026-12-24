import C30RTod5TheActualMixedRindlerCapScreenIsExactlyThePhysicalLimitOfTheSameOriginalPositiveRowsInItsOwnInstalledAnglesR5
import C30RTod5BothCountedMixedTypesSupplyTheirOwnIntrinsicRindlerCapDataAtTheirVerySameActualTemporalZeroSectionR2
import C30RTod5TheOriginalStationaryActionAndTheSamePhysicalCapAngleGiveItsLiteralJointDerivativeAndItsActualTimeGenerator
import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- Choose one cap and only its actual horizon fields before any cutoff.
Its receiving angles are restrictions of the very same physical
Rindler rooms; the two transition derivatives and the exact written
positive screen and phase all refer to that one choice. -/
theorem c30rTod5_the_actual_mixed_rim_owns_one_pre_cut_cap_with_its_own_true_receiving_angles_positive_angular_rows_and_travel_phase
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(kp:0<κ)(ηp:0<η)
    (model:OriginalFiniteTrueAllTimeRindlerAtlas H G κ)
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y))
    (P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
        H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y))):
    letI:ChartedSpace Ω C:=W.charted
    ∃ (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
      (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
      (phase:C30RTod5ActualCommonCapAngularPhase X)
      (θ:C→OpenPartialHomeomorph C Ω),
      phase.action=P ∧ phase.ang=1 ∧ phase.drift=0 ∧ (∀y,X.Γ y=1) ∧
      ∀j:C,(θ j).source=mark ⁻¹' (A (mark j)).near ∧ j∈(θ j).source ∧
        (∀z,(θ j) z=(A (mark j)).θ (mark z)) ∧
        (∀z,(θ j).symm z=mark.symm ((A (mark j)).θ.symm z)) ∧
        ContMDiffOn PC PC ∞ (θ j) (θ j).source ∧
        ContMDiffOn PC PC ∞ (θ j).symm (θ j).target ∧
        ∀y∈(θ j).source,
          c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=
              c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y) ∧
          (∀v:Ω,v≠0→0<c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y) v v) ∧
          DifferentiableAt ℝ ((A (mark y)).θ∘(A (mark j)).θ.symm:Ω→Ω) (θ j y) ∧
          let move (z:ℝ×Ω):Ω:=(A (mark j)).θ
            (mark (P.eval z.1 (mark.symm ((A (mark j)).θ.symm z.2))))
          HasFDerivAt move (fderiv ℝ move (0,θ j y)) (0,θ j y) ∧
            fderiv ℝ move (0,θ j y) (1,0)=mfderiv PC PC (θ j) y (X.Y y):=by
  classical
  letI:ChartedSpace Ω C:=W.charted
  letI:IsManifold PC ∞ C:=W.manifold
  obtain ⟨A,X,vel,gram,ps⟩:=
    c30rTod5_the_original_mixed_terminal_packet_produces_its_actual_positive_screen_and_its_actual_single_stationary_cap_drift
      adm N W l late mark G κ η ηp model event P pc flight
  let phase:=C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction X P ps 1
    (fun y=>by rw [one_smul];exact (vel y).2.1) (fun y=>(vel y).2.2)
  obtain ⟨θ,tθ⟩:=c30rTod5_the_one_genuine_mixed_cap_has_the_actual_limit_screen_and_uniform_positive_normalized_raw_price
    adm N W l late mark G κ kp A event X gram
  refine ⟨A,X,phase,θ,rfl,rfl,rfl,fun y=>(vel y).1,?_⟩
  intro j
  obtain ⟨src,self,fw,bw,ss,sb,γ,_⟩:=tθ j
  refine ⟨src,self,fw,bw,ss,sb,?_⟩
  let e:=θ j
  intro y hy
  let z:=e y
  have zt:z∈e.target:=e.map_source hy
  have rev:e.symm z=y:=e.left_inv hy
  have ed:MDifferentiableAt PC PC e y:=(ss.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have eid:MDifferentiableAt PC PC e.symm z:=(sb.contMDiffAt (e.open_target.mem_nhds zt)).mdifferentiableAt (by simp)
  have leg(v:Ω):mfderiv PC PC e y (mfderiv PC PC e.symm z v)=v:=by
    have same:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 z] id:=(e.open_target.eventually_mem zt).mono (fun _ ht=>e.right_inv ht)
    have h:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) z (rev.symm ▸ ed) eid v
    rw [same.mfderiv_eq,mfderiv_id,rev] at h
    exact h.symm
  refine ⟨γ y hy,?_,?_,?_⟩
  · intro u un
    rw [←γ y hy]
    change 0<X.γ (e.symm z) (mfderiv PC PC e.symm z u) (mfderiv PC PC e.symm z u)
    apply (X.positive _).2.2
    intro h
    apply un
    rw [←leg u,h]
    exact map_zero (mfderiv PC PC e y)
  · have md:MDifferentiableAt PC PC (θ y) y:=
      ((tθ y).2.2.2.2.1.contMDiffAt ((θ y).open_source.mem_nhds (tθ y).2.1)).mdifferentiableAt (by simp)
    have md₀:MDifferentiableAt PC PC (θ y) (e.symm z):=by rw [rev];exact md
    have dg:MDifferentiableAt PC PC ((θ y)∘e.symm:Ω→Ω) z:=md₀.comp z eid
    have eq:((θ y)∘e.symm:Ω→Ω)=((A (mark y)).θ∘(A (mark j)).θ.symm:Ω→Ω):=by
      funext v
      change (θ y) ((θ j).symm v)=(A (mark y)).θ ((A (mark j)).θ.symm v)
      rw [(tθ y).2.2.1,bw,Homeomorph.apply_symm_apply]
    rw [eq] at dg
    exact mdifferentiableAt_iff_differentiableAt.mp dg
  · intro move
    have exactMove:(fun w:ℝ×Ω=>e (P.eval w.1 (e.symm w.2)))=move:=by
      funext w
      change (θ j) (P.eval w.1 ((θ j).symm w.2))=_
      rw [fw,bw]
    have h:=c30rTod5_the_actual_cap_angles_differentiate_the_true_stationary_action_with_exactly_the_original_time_column
      P.eval P.zero ps e ss sb z zt
    dsimp only at h
    rw [exactMove,rev,←(vel y).2.1] at h
    exact ⟨h.1,h.2.1⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_rim_owns_one_pre_cut_cap_with_its_own_true_receiving_angles_positive_angular_rows_and_travel_phase
