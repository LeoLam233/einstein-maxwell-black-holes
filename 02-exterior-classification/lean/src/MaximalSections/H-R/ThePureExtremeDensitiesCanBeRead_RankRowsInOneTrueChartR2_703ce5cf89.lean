import C30RTod5TheActuallyInstalledCapCarriesItsTwoNativeDensitizedCancellationsOnItsLiteralAngularImageWithNoOffChartExtension

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Gram" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

private theorem tod5_true_written_cap_rank_congruence
    (g:Gram)(A J:Ω→L[ℝ]Ω)(v:Ω)(inv:A (J v)=v)(l k:ℝ):
    (k • c30rTod5NativeSharpEndScreen g v l).bilinearComp A A =
      k • c30rTod5NativeSharpEndScreen (g.bilinearComp A A) (J v) l:=by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  simp [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.bilinearComp,inv]

/-- The already known intrinsic cap identities can be compared to its
exact written rank-one formula on just the actual target of one angle.
No simplification of a heterogeneous record is needed. -/
theorem c30rTod5_the_true_pure_cap_densities_follow_directly_from_the_written_rank_and_the_actual_original_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (e:OpenPartialHomeomorph C Ω)(es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (X Z:C30RTod5FixedNativePhysicalTerminalCapAngles C)(trace:C→ℝ×ℝ×ℝ)(s:ℝ)
    (Γ₀ Γ:Ω→ℝ)(γ₀ γ:Ω→Gram)(Y₀ Y W₀ W:Ω→Ω)
    (pay:C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z)
    (intrinsic:∀y:C,
      let tr:=trace y
      let k:=actualAngularCapCanonicalFactor s (X.γ y (X.Y y) (X.Y y)) tr.1 tr.2.1 tr.2.2
      Z.Γ y=k*X.Γ y ∧ Z.γ y=k • c30rTod5NativeSharpEndScreen (X.γ y) (X.Y y) (actualAngularCapJitter s) ∧
      Z.Y y=X.Y y ∧ Z.W y=X.W y)
    (original:∀x∈e.target,Γ₀ x=X.Γ (e.symm x)∧γ₀ x=c30rTod5LiteralAngularGramWrittenIn X.γ e x∧
      Y₀ x=mfderiv I₂ I₂ e (e.symm x) (X.Y (e.symm x))∧W₀ x=mfderiv I₂ I₂ e (e.symm x) (X.W (e.symm x)))
    (written:∀x∈e.target,
      let tr:=trace (e.symm x)
      let k:=actualAngularCapCanonicalFactor s (γ₀ x (Y₀ x) (Y₀ x)) tr.1 tr.2.1 tr.2.2
      Γ x=k*Γ₀ x ∧ γ x=k • c30rTod5NativeSharpEndScreen (γ₀ x) (Y₀ x) (actualAngularCapJitter s) ∧
      Y x=Y₀ x∧W x=W₀ x):
    ∀z∈e.target,C30RTod5BothWrittenCapDensitiesCancelAt Γ γ Y W z:=by
  apply c30rTod5_the_same_written_cap_density_cancellations_hold_on_its_actual_receiving_angle_with_no_off_chart_agreement Z pay e es ei Γ γ Y W
  intro x xt
  let y:=e.symm x
  let A:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm x
  let J:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e y
  let u:Ω:=X.Y y
  have ys:y∈e.source:=e.map_target xt
  have xy:e y=x:=e.right_inv xt
  have si:ContMDiffAt I₂ I₂ ∞ e.symm (e y):=xy.symm ▸ ei.contMDiffAt (e.open_target.mem_nhds xt)
  have sj:ContMDiffAt I₂ I₂ ∞ e y:=es.contMDiffAt (e.open_source.mem_nhds ys)
  have near:(e.symm∘e:C→C)=ᶠ[𝓝 y](id:C→C):=(e.open_source.eventually_mem ys).mono (fun _ z=>e.left_inv z)
  have inv:A (J u)=u:=by
    have md:=near.mfderiv_eq (I:=I₂) (I':=I₂)
    rw [mfderiv_id] at md
    have dx:=mfderiv_comp_apply y (si.mdifferentiableAt (by simp)) (sj.mdifferentiableAt (by simp)) u
    have df:(mfderiv I₂ I₂ e.symm (e y):Ω→L[ℝ]Ω) (J u)=u:=dx.symm.trans (DFunLike.congr_fun md u)
    rw [xy] at df
    exact df
  obtain ⟨oΓ,oγ,oY,oW⟩:=original x xt
  obtain ⟨xΓ,xγ,xY,xW⟩:=written x xt
  obtain ⟨pΓ,pγ,pY,pW⟩:=intrinsic y
  let tr:=trace y
  let k(v:ℝ):ℝ:=actualAngularCapCanonicalFactor s v tr.1 tr.2.1 tr.2.2
  have g₀:γ₀ x=(X.γ y).bilinearComp A A:=oγ
  have v₀:Y₀ x=J u:=oY
  have h₀:γ₀ x (Y₀ x) (Y₀ x)=X.γ y u u:=by
    rw [g₀,v₀]
    change X.γ y (A (J u)) (A (J u))=_
    rw [inv]
  have k₀:k (γ₀ x (Y₀ x) (Y₀ x))=k (X.γ y u u):=congrArg k h₀
  have Γeq:Γ x=Z.Γ y:=xΓ.trans ((congrArg₂ (fun z q:ℝ=>z*q) k₀ oΓ).trans pΓ.symm)
  have g₁:γ x=k (X.γ y u u) • c30rTod5NativeSharpEndScreen ((X.γ y).bilinearComp A A) (J u) (actualAngularCapJitter s):=by
    change γ x=k (γ₀ x (Y₀ x) (Y₀ x)) • c30rTod5NativeSharpEndScreen (γ₀ x) (Y₀ x) (actualAngularCapJitter s) at xγ
    rw [k₀,g₀,v₀] at xγ
    exact xγ
  have zγ:Z.γ y=k (X.γ y u u) • c30rTod5NativeSharpEndScreen (X.γ y) u (actualAngularCapJitter s):=pγ
  have hγ:(k (X.γ y u u) • c30rTod5NativeSharpEndScreen (X.γ y) u (actualAngularCapJitter s)).bilinearComp A A =
      k (X.γ y u u) • c30rTod5NativeSharpEndScreen ((X.γ y).bilinearComp A A) (J u) (actualAngularCapJitter s):=
    tod5_true_written_cap_rank_congruence (X.γ y) A J u inv (actualAngularCapJitter s) (k (X.γ y u u))
  have γeq:γ x=c30rTod5LiteralAngularGramWrittenIn Z.γ e x:=
    (g₁.trans hγ.symm).trans (congrArg (fun g:Gram=>g.bilinearComp A A) zγ.symm)
  exact ⟨Γeq,γeq,xY.trans (oY.trans (congrArg J pY.symm)),xW.trans (oW.trans (congrArg J pW.symm))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_pure_cap_densities_follow_directly_from_the_written_rank_and_the_actual_original_angle
