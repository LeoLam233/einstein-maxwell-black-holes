import C30RTod5EveryActualStationaryMotionPreservesItsOwnMixedZeroScreenBetweenTheTrueReceivingAngularChartsEvenAtAnUnattainedCornerR3
import C30RTod5TheSameMixedCapAngleAndPhysicalRindlerRoomsGiveOneFinitePositiveOldTravelWidthBeforeTheActualCutoffR3

namespace EMClassification.Tod4
open Set Filter Topology Function C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

set_option maxHeartbeats 0 in
/-- Preserve the full intrinsic physical screen on the two actual
receiving angles, before ever differentiating its density on the pure
signed cap. The missing corner is not a spacetime point. -/
theorem c30rTod5_the_fixed_actual_mixed_cap_has_its_original_angular_isometry_in_every_real_time_on_its_identical_angular_manifold
    (H:ClassificationInput (M:=M) (S:=S))
    {C K:Type*}[TopologicalSpace C][TopologicalSpace K][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    (mark:C≃ₜK)(G:Ω×K→M)(κ η:ℝ)(ηp:0<η)
    (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
    (P:StationaryFlow C)
    (PS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (θ:C→OpenPartialHomeomorph C Ω)
    (xΓ:∀y,X.Γ y=1)
    (own:∀j,j∈(θ j).source)
    (src:∀j,(θ j).source=mark ⁻¹' (A (mark j)).near)
    (val:∀j z,(θ j) z=(A (mark j)).θ (mark z))
    (inv:∀j z,(θ j).symm z=mark.symm ((A (mark j)).θ.symm z))
    (smo:∀j,ContMDiffOn I₂ I₂ ∞ (θ j) (θ j).source)
    (ism:∀j,ContMDiffOn I₂ I₂ ∞ (θ j).symm (θ j).target)
    (ν:∀j y,y∈(θ j).source→
      c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) ((θ j) y)=
       c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g ((θ j) y))
    (flow:∀s p,p∈truePositiveNormalSquare η→
      clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→∀y,
      H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (P.eval s y))):
    (∀s y,X.Γ (P.eval s y)=X.Γ y) ∧
    ∀s y u v,X.γ (P.eval s y) (mfderiv I₂ I₂ (P.eval s) y u) (mfderiv I₂ I₂ (P.eval s) y v)=X.γ y u v:=by
  classical
  refine ⟨fun s y=>(xΓ (P.eval s y)).trans (xΓ y).symm,?_⟩
  intro s y u v
  let E:=θ y
  let Q:=P.eval s
  let Y:=Q y
  let F:=θ Y
  let A₀:=A (mark y)
  let B₀:=A (mark Y)
  let σ:Ω→Ω:=F∘Q∘E.symm
  let PK:K→K:=mark∘Q∘mark.symm
  have sm:ContMDiff I₂ I₂ ∞ Q:=PS.comp (contMDiff_const.prodMk contMDiff_id)
  have ep:y∈E.source:=own y
  have fp:Y∈F.source:=own Y
  have E₀:E y∈E.target:=E.map_source ep
  have E₁:E.symm (E y)=y:=E.left_inv ep
  have F₀:F Y∈F.target:=F.map_source fp
  have F₁:F.symm (F Y)=Y:=F.left_inv fp
  have Aroom:mark y∈A₀.near:=by simpa only [E,src,mem_preimage,A₀] using ep
  have Broom:PK (mark y)∈B₀.near:=by
    simpa only [F,src,mem_preimage,B₀,PK,Function.comp_apply,mark.symm_apply_apply,Y] using fp
  have PKC:Continuous PK:=mark.continuous.comp (sm.continuous.comp mark.symm.continuous)
  have qI:ContMDiffAt I₂ I₂ ∞ (Q∘E.symm) (E y):=
    sm.contMDiffAt.comp _ ((ism y).contMDiffAt (E.open_target.mem_nhds E₀))
  have qF:Q (E.symm (E y))∈F.source:=by simpa only [E₁] using fp
  have fA:ContMDiffAt I₂ I₂ ∞ (F:C→Ω) ((Q∘E.symm) (E y)):=
    (smo Y).contMDiffAt (F.open_source.mem_nhds qF)
  have fD:ContMDiffAt I₂ I₂ ∞ σ (E y):=fA.comp (E y) qI
  have std:(B₀.θ∘PK∘A₀.θ.symm)=σ:=by
    funext z
    change B₀.θ (mark (Q (mark.symm ((A (mark y)).θ.symm z))))=F (Q (E.symm z))
    rw [val Y,inv y]
  have pin:∀p∈truePositiveNormalSquare η,∀k:K,
      clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→
      H.flow.eval s (G (p,k))=G (clockedOriginalNormalMove κ s p,PK k):=by
    intro p hp k ht
    have h:=flow s p hp ht (mark.symm k)
    rwa [mark.apply_symm_apply] at h
  have good:=c30rTod5_the_actual_mixed_stationary_action_preserves_the_identical_zero_screen_under_its_true_moving_angular_jacobian
    H G κ s η ηp PK PKC pin A₀ B₀ (mark y) Aroom Broom (by
      rw [std,←val y y];exact fD.contDiffAt.differentiableAt (by simp))
  have good'(a b:Ω):
      c30rTod5LiteralAngularGramWrittenIn X.γ F (F Y)
        (fderiv ℝ σ (E y) a) (fderiv ℝ σ (E y) b)=
      c30rTod5LiteralAngularGramWrittenIn X.γ E (E y) a b:=by
    have h:=good a b
    have ek:PK (mark y)=mark Y:=by simp only [PK,Function.comp_apply,mark.symm_apply_apply,Y]
    rw [ek,std] at h
    have ja:A₀.θ (mark y)=E y:=(val y y).symm
    have jb:B₀.θ (mark Y)=F Y:=(val Y Y).symm
    rw [ja,jb] at h
    rw [ν Y Y fp,ν y y ep]
    exact h
  have Eproj(w:Ω):mfderiv I₂ I₂ E.symm (E y) (mfderiv I₂ I₂ E y w)=w:=by
    have ev:(E.symm∘E)=ᶠ[𝓝 y] id:=(E.open_source.eventually_mem ep).mono (fun v hv=>E.left_inv hv)
    have calcD:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂) y
      (((ism y).contMDiffAt (E.open_target.mem_nhds E₀)).mdifferentiableAt (by simp))
      (((smo y).contMDiffAt (E.open_source.mem_nhds ep)).mdifferentiableAt (by simp)) w
    change mfderiv I₂ I₂ ((E.symm:Ω→C)∘(E:C→Ω)) y w=_ at calcD
    rw [ev.mfderiv_eq (I:=I₂) (I':=I₂),mfderiv_id] at calcD
    exact calcD.symm
  have Fproj(w:Ω):mfderiv I₂ I₂ F.symm (F Y) (fderiv ℝ σ (E y) w)=
      mfderiv I₂ I₂ Q y (mfderiv I₂ I₂ E.symm (E y) w):=by
    have atS:σ (E y)=F Y:=by change F (Q (E.symm (E y)))=F Y;rw [E₁]
    have vw:∀ᶠ v in 𝓝 (E y),(Q∘E.symm) v∈F.source:=
      qI.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds qF)
    have ev:(F.symm∘σ)=ᶠ[𝓝 (E y)] Q∘E.symm:=vw.mono (fun v hv=>F.left_inv hv)
    have hcomp:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂) (E y)
      (((ism Y).contMDiffAt (F.open_target.mem_nhds (atS.symm ▸ F₀))).mdifferentiableAt (by simp))
      (fD.mdifferentiableAt (by simp)) w
    rw [ev.mfderiv_eq (I:=I₂) (I':=I₂),mfderiv_eq_fderiv,atS] at hcomp
    have D:=mfderiv_comp_apply (I:=I₂) (I':=I₂) (I'':=I₂) (E y)
      (sm.mdifferentiableAt (by simp))
      (((ism y).contMDiffAt (E.open_target.mem_nhds E₀)).mdifferentiableAt (by simp)) w
    change (mfderiv I₂ I₂ (Q∘(E.symm:Ω→C)) (E y) w :Ω)=
      mfderiv I₂ I₂ Q (E.symm (E y)) (mfderiv I₂ I₂ E.symm (E y) w) at D
    rw [E₁] at D
    exact hcomp.symm.trans D
  let A₁:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ E y
  let B₁:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ Q y
  let A₂:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ E.symm (E y)
  let B₂:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ F.symm (F Y)
  have M:=good' (A₁ u) (A₁ v)
  change X.γ (F.symm (F Y)) (B₂ (fderiv ℝ σ (E y) (A₁ u))) (B₂ (fderiv ℝ σ (E y) (A₁ v))) =
    X.γ (E.symm (E y)) (A₂ (A₁ u)) (A₂ (A₁ v)) at M
  have ru:B₂ (fderiv ℝ σ (E y) (A₁ u))=B₁ u:=(Fproj (A₁ u)).trans (congrArg B₁ (Eproj u))
  have rv:B₂ (fderiv ℝ σ (E y) (A₁ v))=B₁ v:=(Fproj (A₁ v)).trans (congrArg B₁ (Eproj v))
  have eu:A₂ (A₁ u)=u:=Eproj u
  have ev:A₂ (A₁ v)=v:=Eproj v
  change X.γ Y (B₁ u) (B₁ v)=X.γ y u v
  simpa only [F₁,E₁,ru,rv,eu,ev] using M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_actual_mixed_cap_has_its_original_angular_isometry_in_every_real_time_on_its_identical_angular_manifold
