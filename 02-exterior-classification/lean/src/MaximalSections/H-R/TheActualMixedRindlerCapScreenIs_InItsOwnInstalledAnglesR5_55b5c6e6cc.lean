import C30RTod5EveryActualMixedRindlerReceivingRoomCanBeTheLiteralSmoothTerminalCapAngleOfItsOwnFixedZeroClockR2
import C30RTod5TheSameActualMixedGramApproachesItsExactRindlerCapMatrixUniformlyOnEveryCompactSubroomR2
import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix Metric
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The physical model used by these two genuine kinds of mixed ends is
not an independently named angular metric. On every compact native
receiving subroom it is the limit of the same true pulling metric,
and the screen written in the installed cap is the very same form. -/
theorem c30rTod5_the_one_genuine_mixed_cap_has_the_actual_limit_screen_and_uniform_positive_normalized_raw_price
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ)(kp:0<κ)
    (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y)) :
    letI:ChartedSpace Ω C:=W.charted
    ∀ (X:C30RTod5FixedNativePhysicalTerminalCapAngles C),
      (∀j y,mark y∈(A (mark j)).near→
        let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark j)).θ
        let L:Ω→L[ℝ]Ω:=mfderiv PC PC θ y
        X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ y)).bilinearComp L L)→
      ∃θ:C→OpenPartialHomeomorph C Ω,∀j:C,
        (θ j).source=mark ⁻¹' (A (mark j)).near ∧ j∈(θ j).source ∧
        (∀z,(θ j) z=(A (mark j)).θ (mark z)) ∧
        (∀z,(θ j).symm z=mark.symm ((A (mark j)).θ.symm z)) ∧
        ContMDiffOn PC PC ∞ (θ j) (θ j).source ∧ ContMDiffOn PC PC ∞ (θ j).symm (θ j).target ∧
        (∀y∈(θ j).source,
          c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=
            c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y)) ∧
        ∀ (B:Set C),IsCompact B→B⊆(θ j).source→
          let P(y:C):=c30rTod5NormalizedMixedRindlerFourMatrix κ
            (c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y))
          ContinuousOn P B ∧ (∀y∈B,(P y).det<0 ∧ ((P y)⁻¹) 0 0<0) ∧
          ∀ε>0,∃d>0,d≤(A (mark j)).ζ ∧
            ∀y∈B,∀r∈Ioo (0:ℝ) d,∀t:ℝ,
              let p:=c30rTod5GenuineMixedAngularInjection (θ j y)+r • (eAxis 0+eAxis 1)
              p∈(A (mark j)).O ∧ (A (mark j)).X p=G ((r,r),mark y) ∧
              dist (c30rTod5MixedNativeTravelGram κ
                (restMassActualNativeSpacetimeTensorPull ((H.flow.eval t)∘(A (mark j)).X) H.g) p) (P y)<ε :=by
  letI:ChartedSpace Ω C:=W.charted
  letI:IsManifold PC ∞ C:=W.manifold
  intro X read
  obtain ⟨θ,θs⟩:=
    c30rTod5_an_actual_mixed_rindler_cover_supplies_the_literal_two_smooth_directions_of_every_registered_cap_angle
      adm N W l late mark G κ A event
  refine ⟨θ,?_⟩
  intro j
  obtain ⟨src,self,θread,θinv,es,ei⟩:=θs j
  let γ:=c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g
  let e:=θ j
  have right(y:C)(hy:y∈e.source)(v:Ω):
      (mfderiv PC PC e y) (mfderiv PC PC e.symm (e y) v)=v:=by
    have t:e y∈e.target:=e.map_source hy
    let x:=e y
    have eF:MDifferentiableAt PC PC e (e.symm x):=
      (e.left_inv hy).symm ▸ ((es.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    have eB:MDifferentiableAt PC PC e.symm x:=
      (ei.contMDiffAt (e.open_target.mem_nhds t)).mdifferentiableAt (by simp)
    have same:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 x] id:=(e.open_target.eventually_mem t).mono (fun _ h=>e.right_inv h)
    have h:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) x eF eB v
    rw [same.mfderiv_eq,mfderiv_id,e.left_inv hy] at h
    exact h.symm
  have gram(y:C)(hy:y∈e.source):c30rTod5LiteralAngularGramWrittenIn X.γ e (e y)=γ (e y):=by
    have s:mark y∈(A (mark j)).near:=by
      change y∈(θ j).source at hy
      rw [src] at hy
      exact hy
    have eq:(e:C→Ω)=(c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark j)).θ:C→Ω):=
      funext θread
    have hr:X.γ y=(γ (e y)).bilinearComp (mfderiv PC PC e y) (mfderiv PC PC e y):=by
      rw [eq]
      exact read j y s
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    change X.γ (e.symm (e y)) (mfderiv PC PC e.symm (e y) u) (mfderiv PC PC e.symm (e y) v)=γ (e y) u v
    rw [e.left_inv hy,hr]
    change γ (e y) (mfderiv PC PC e y (mfderiv PC PC e.symm (e y) u))
      (mfderiv PC PC e y (mfderiv PC PC e.symm (e y) v))=_
    rw [right y hy u,right y hy v]
  refine ⟨src,self,θread,θinv,es,ei,gram,?_⟩
  intro B Bc Bj P
  have pos(y:C)(hy:y∈e.source)(v:Ω)(hv:v≠0):0<γ (e y) v v:=by
    rw [←gram y hy]
    change 0<X.γ (e.symm (e y)) (mfderiv PC PC e.symm (e y) v) (mfderiv PC PC e.symm (e y) v)
    rw [e.left_inv hy]
    apply (X.positive y).2.2
    intro zero
    have z₀ : mfderiv PC PC e.symm (e y) v=0 := zero
    let A' : Ω→L[ℝ]Ω:=mfderiv PC PC e y
    have row:=right y hy v
    change A' (mfderiv PC PC e.symm (e y) v)=v at row
    exact hv (row.symm.trans ((congrArg A' z₀).trans (map_zero A')))
  let R:Set K:=mark '' B
  have rC:IsCompact R:=Bc.image mark.continuous
  have rA:R⊆(A (mark j)).near:=by
    rintro _ ⟨y,hy,rfl⟩
    have h:=Bj hy
    rw [src] at h
    exact h
  have dθ(y:K)(hy:y∈R):DifferentiableAt ℝ ((A y).θ∘(A (mark j)).θ.symm:Ω→Ω) ((A (mark j)).θ y):=by
    obtain ⟨z,hz,rfl⟩:=hy
    have iz:z∈e.source:=Bj hz
    have jz:z∈(θ z).source:=(θs z).2.1
    have zu:e z∈e.target:=e.map_source iz
    have eS:ContMDiffAt PC PC ∞ e.symm (e z):=
      ei.contMDiffAt (e.open_target.mem_nhds zu)
    have zS:ContMDiffAt PC PC ∞ (θ z) (e.symm (e z)):=
      (e.left_inv iz).symm ▸ ((θs z).2.2.2.2.1.contMDiffAt ((θ z).open_source.mem_nhds jz))
    have f : ((θ z)∘e.symm:Ω→Ω)=(A (mark z)).θ∘(A (mark j)).θ.symm:=by
      funext x
      change θ z ((θ j).symm x)=_
      rw [(θs z).2.2.1,θinv,mark.apply_symm_apply]
      rfl
    rw [←f,←θread z]
    exact ((zS.comp _ eS).mdifferentiableAt (by simp)).differentiableAt
  have pR(y:K)(hy:y∈R)(u:Ω)(un:u≠0):0<c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g ((A (mark j)).θ y) u u:=by
    obtain ⟨z,hz,rfl⟩:=hy
    rw [←θread z]
    exact pos z (Bj hz) u un
  have Q:=c30rTod5_the_same_mixed_end_supplies_the_uniform_full_gram_price_for_its_native_rindler_cap_on_every_compact_subroom
    H G κ kp A (mark j) R rC rA dθ pR
  have eQ(y:C)(hy:y∈B):P y=c30rTod5NormalizedMixedRindlerFourMatrix κ
      (c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g ((A (mark j)).θ (mark y))):=by
    change c30rTod5NormalizedMixedRindlerFourMatrix κ
      (c30rTod5LiteralAngularGramWrittenIn X.γ e (e y))=_
    rw [gram y (Bj hy),θread]
  refine ⟨(Q.1.comp mark.continuous.continuousOn (fun y hy=>mem_image_of_mem _ hy)).congr (fun y hy=>eQ y hy),
    ?_,?_⟩
  · intro y hy;rw [eQ y hy];exact Q.2.1 _ (mem_image_of_mem _ hy)
  · intro ε ep
    obtain ⟨d,dp,dw,price⟩:=Q.2.2 ε ep
    refine ⟨d,dp,dw,?_⟩
    intro y hy r hr t
    rw [eQ y hy,show θ j y=(A (mark j)).θ (mark y) from θread y]
    exact price (mark y) (mem_image_of_mem _ hy) r hr t
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_one_genuine_mixed_cap_has_the_actual_limit_screen_and_uniform_positive_normalized_raw_price
