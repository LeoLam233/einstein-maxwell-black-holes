import C30RTod6TheGenuineInstalledCapSeedOfOneTruncationRestrictsToItsOldParameterInPlaceWithExactlyTheSameWrittenFieldsOnTheSameTwoPages
import C30RSeatEndsTheSignedTangentVelocityOfTheActualChosenCapWritesInEveryTrueReceivingChartAsTheSameOrdinaryOriginalStationaryAngleDerivativeR5
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix C30RSeatEnds
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => ℝ×ℝ
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}
variable {I:Type*}[Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "Q" => C30RBase H


theorem c30rTod6_one_genuine_parameter_cap_read_on_its_own_unit_slice_has_all_old_normalized_rows_and_all_sharp_rank_and_power_readings_in_each_true_positive_terminal_chart
    [ChartedSpace SpaceModel (OrbitSpace H.flow H.outside)]
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
    (d:c30rTod5SameOriginalCut B.log c→ℝ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q Aw Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L Idx){band:Set ℝ}
    (K:C30RTod5OriginalAngularCapSeed R band)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
    (rd:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val):
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
    letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(i:I)(im:IsManifold I₂ ∞ (Y i))
      (X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(P:StationaryFlow (Y i))(a:ℝ),
      (∀y,G.Γ (some i) 1 y=X.Γ y ∧ G.γ (some i) 1 y=X.γ y ∧ G.Yfield (some i) 1 y=X.Y y)→
      ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×Y i=>P.eval w.1 w.2)→
      C30RTod5CapActionPreservesItsLiteralShape X P→
      (∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))→
      (∀t y,trace (some i) (P.eval t y)=trace (some i) y)→
      ContMDiff I₂ 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ (trace (some i))→
      (∀y,X.Γ y=1)→
      let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun v:Idx=>v.isSome) trace
      (∀y,G'.Γ (some i) 1 y=G.Γ (some i) 1 y ∧ G'.γ (some i) 1 y=G.γ (some i) 1 y ∧ G'.Yfield (some i) 1 y=G.Yfield (some i) 1 y)→
      (∀(x:Y i)(t:ℝ)(v:Ω),v∈(B.angle (some i) x).target→t∈band→
        let j:Aw:=⟨some i,x⟩
        K.Γ j (t,v)=G'.capGamma B.angle j (t,v) ∧
        K.γ j (t,v)=G'.capScreen B.angle j (t,v) ∧ K.Y j (t,v)=G'.capY B.angle j (t,v))→
      ∀(one:1∈band)(s:ℝ),s∈band→s∈Icc (0:ℝ) 1→
      let O:=c30rTod6TheOldAngleOfThisSamePositiveParameterFilling K one
      (∀(x:Y i),let j:Aw:=⟨some i,x⟩;let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x
        ∀y∈e.source,O.Γ j (1,e y)=1 ∧ (∀v w:Ω,O.γ j (1,e y) v w=X.γ y (mfderiv I₂ I₂ e.symm (e y) v) (mfderiv I₂ I₂ e.symm (e y) w)) ∧
            O.Y j (1,e y)=a • deriv (fun t:ℝ=>e (P.eval t y)) 0) ∧
      (∀(x:Y i),let j:Aw:=⟨some i,x⟩;let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x;∀v∈e.target,
        let g:=O.γ j (1,v);let Y₀:=O.Y j (1,v);let tr:=trace (some i) (e.symm v)
        let h:=actualAngularCapCanonicalFactor s (g Y₀ Y₀) tr.1 tr.2.1 tr.2.2
        K.Γ j (s,v)=h*O.Γ j (1,v) ∧ K.γ j (s,v)=h • c30rTod5NativeSharpEndScreen g Y₀ (actualAngularCapJitter s) ∧ K.Y j (s,v)=Y₀) ∧
      ∀(x:Y i),let j:Aw:=⟨some i,x⟩
        let Γ:=fun θ:Ω=>K.Γ j (s,θ)
        let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>K.γ j (s,θ))
        let Y':=fun θ:Ω=>K.Y j (s,θ)
        ∀z∈Prod.snd '' (A.terminal j).target,
          0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
          DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
          fderiv ℝ Γ z (Y' z)=0 ∧ c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0:=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
  letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  intro G trace i im X P a exactField ps keep gen fixed trS Γone G' unitField lit one s sb sp O
  letI:IsManifold I₂ ∞ (Y i):=im
  have old (x:Y i)(v:Ω)(vt:v∈(B.angle (some i) x).target):
      let j:Aw:=⟨some i,x⟩
      O.Γ j (1,v)=G.capGamma B.angle j (1,v) ∧
      O.γ j (1,v)=G.capScreen B.angle j (1,v) ∧ O.Y j (1,v)=G.capY B.angle j (1,v):=by
    intro j
    let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x
    let b:Y i:=e.symm v
    let C:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm v
    change K.Γ j (1,v)=G.capGamma B.angle j (1,v) ∧ K.γ j (1,v)=G.capScreen B.angle j (1,v) ∧ K.Y j (1,v)=G.capY B.angle j (1,v)
    obtain ⟨Γ,γ,Y'⟩:=lit x 1 v vt one
    obtain ⟨g,h,y⟩:=unitField b
    refine ⟨Γ.trans g,γ.trans ?_,Y'.trans ?_⟩
    · change ((G'.γ (some i) 1 b).bilinearComp C C) = ((G.γ (some i) 1 b).bilinearComp C C)
      rw [h]
    · change mfderiv I₂ I₂ e b (G'.Yfield (some i) 1 b)=mfderiv I₂ I₂ e b (G.Yfield (some i) 1 b)
      rw [y]
  refine ⟨?_,?_,?_⟩
  · intro x j e y ys
    let b:=e.symm (e y)
    have byEq : b=y:=e.left_inv ys
    let C:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm (e y)
    have leaf (v w:Ω) : G.γ (some i) 1 b (C v) (C w)=X.γ y (C v) (C w):=by
      rw [byEq,(exactField y).2.1]
      rfl
    have leafY : mfderiv I₂ I₂ e b (G.Yfield (some i) 1 b)=mfderiv I₂ I₂ e y (X.Y y):=by
      rw [byEq,(exactField y).2.2]
    obtain ⟨h₀,h₁,h₂⟩:=old x (e y) (e.map_source ys)
    have g : G.Γ (some i) 1 b=1:=(exactField b).1.trans (Γone b)
    refine ⟨h₀.trans g,?_,h₂.trans (leafY.trans ?_)⟩
    · intro v w
      exact (congrArg (fun q:Ω→L[ℝ]Ω→L[ℝ]ℝ=>q v w) h₁).trans (leaf v w)
    · exact the_true_same_cap_Y_read_in_the_actual_end_angle_is_the_signed_original_stationary_scalar_time_derivative_in_that_one_receiving_chart
        X P a ps gen e (B.angleSmooth (some i) x) y ys
  · intro x j e v vt g Y₀ tr h
    obtain ⟨h₀,h₁,h₂⟩:=old x v vt
    obtain ⟨r₀,r₁,r₂⟩:=lit x s v vt sb
    obtain ⟨q₀,q₁,q₂,_⟩:=c30rTod6_the_true_angular_book_and_its_original_three_Ernst_traces_read_the_same_rank_one_perturbation_in_the_actual_terminal_chart
      G (fun v:Idx=>v.isSome) trace B.angle j (by rfl) B.angleSmooth B.angleInvSmooth (s,v) vt
    have hG:g=G.capScreen B.angle j (1,v):=h₁
    have hY:Y₀=G.capY B.angle j (1,v):=h₂
    let l:=actualAngularCapCanonicalFactor s (G.capScreen B.angle j (1,v) (G.capY B.angle j (1,v)) (G.capY B.angle j (1,v))) tr.1 tr.2.1 tr.2.2
    have hl:h=l:=by dsimp only [h,l];rw [hG,hY]
    refine ⟨r₀.trans (q₀.trans ?_),r₁.trans (q₁.trans ?_),r₂.trans (q₂.trans h₂.symm)⟩
    · change l*G.capGamma B.angle j (1,v)=h*O.Γ j (1,v)
      rw [hl,h₀]
    · change l • c30rTod5NativeSharpEndScreen (G.capScreen B.angle j (1,v)) (G.capY B.angle j (1,v)) (actualAngularCapJitter s)=h • c30rTod5NativeSharpEndScreen g Y₀ (actualAngularCapJitter s)
      rw [hl,hG,hY]
  · intro x j Γ g Y₀ z zt
    let e:OpenPartialHomeomorph (Y i) Ω:=B.angle (some i) x
    have ht:ContDiffOn ℝ ∞ (fun y:Ω=>trace (some i) (e.symm y)) e.target:=
      (trS.comp_contMDiffOn (B.angleInvSmooth (some i) x)).contDiffOn
    exact c30rTod6_the_same_installed_angular_model_at_every_physical_positive_sharp_parameter_pays_both_power_equations_in_its_own_true_terminal_domain
      B c p d L A R K dom rd G trace i im X P a exactField ps keep gen fixed s sp x z zt ht (fun v vt=>lit x s v vt sb)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_genuine_parameter_cap_read_on_its_own_unit_slice_has_all_old_normalized_rows_and_all_sharp_rank_and_power_readings_in_each_true_positive_terminal_chart
