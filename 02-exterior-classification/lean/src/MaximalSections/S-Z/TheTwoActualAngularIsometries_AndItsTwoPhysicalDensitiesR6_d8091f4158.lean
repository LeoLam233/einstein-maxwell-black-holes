import C30RTod5BothRealCapDriftsPayTheirOwnAngularVolumeCancellationInEachSameSelectedReceivingChart
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
import C30RSeatEndsTheActualCorotatingIsometryCarriesTheGenuineStationaryAngularGeneratorAndLeavesEveryErnstCoefficientOfItsTransformedPhysicalScreenUnchangedR4

namespace EMClassification.Tod4
open Set Function Filter Topology C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Gram" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

private theorem tod5RankCapRead
    (g:Gram)(B J:Ω→L[ℝ]Ω)(v:Ω)(left:B (J v)=v)(l c:ℝ):
    (c • c30rTod5NativeSharpEndScreen g v l).bilinearComp B B=
      c • c30rTod5NativeSharpEndScreen (g.bilinearComp B B) (J v) l:=by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  simp [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.bilinearComp,left]

set_option maxHeartbeats 0 in
/-- The two angular currents of the same extreme cap remain
densitized-solenoidal after its actual angular Ernst rank change.
The two actions are the original period and corotating action;
in particular the proof never divides by either velocity. -/
theorem c30rTod5_the_same_two_commuting_angular_flows_preserve_their_original_canonical_sharp_cap_and_its_two_exact_density_cancellations
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P Q:StationaryFlow C)(a b:ℝ)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
    (qs:ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×C=>Q.eval w.1 w.2))
    (pc:C30RTod5CapActionPreservesItsLiteralShape X P)
    (qc:C30RTod5CapActionPreservesItsLiteralShape X Q)
    (Y:∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))
    (W:∀y,X.W y=b • mfderiv RModel I₂ (fun t:ℝ=>Q.eval t y) 0 (1:ℝ))
    (comm:∀r t y,Q.eval t (P.eval r y)=P.eval r (Q.eval t y))
    (tr:C→ℝ×ℝ×ℝ)(trS:ContMDiff I₂ 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ tr)
    (tp:∀t y,tr (P.eval t y)=tr y)(tq:∀t y,tr (Q.eval t y)=tr y)
    (s:ℝ)(st:s∈Icc (0:ℝ) 1):
    let k:=fun y=>actualAngularCapCanonicalFactor s (X.γ y (X.Y y) (X.Y y)) (tr y).1 (tr y).2.1 (tr y).2.2
    ∃ Z:C30RTod5FixedNativePhysicalTerminalCapAngles C,
      (∀y,Z.Γ y=k y*X.Γ y ∧ Z.γ y=k y • c30rTod5NativeSharpEndScreen (X.γ y) (X.Y y) (actualAngularCapJitter s) ∧
        Z.Y y=X.Y y ∧ Z.W y=X.W y) ∧
      C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z:=by
  intro k
  let Γ:=fun y=>k y*X.Γ y
  let g:=fun y=>k y • c30rTod5NativeSharpEndScreen (X.γ y) (X.Y y) (actualAngularCapJitter s)
  have valid(y:C):0<Γ y ∧ (∀u v,g y u v=g y v u) ∧ ∀u,u≠0→0<g y u u:=by
    have h:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
      (univ:Set ℝ) (fun _=>s) (fun _=>X.Γ y) (fun _=>(tr y).1) (fun _=>(tr y).2.1)
      (fun _=>(tr y).2.2) (fun _=>X.γ y) (fun _=>X.Y y)
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      (fun _ _=>st) (fun _ _=>X.positive y)
    exact (h.2.2.1 0 (mem_univ _)).2
  let Z:C30RTod5FixedNativePhysicalTerminalCapAngles C:=⟨Γ,g,X.Y,X.W,valid,?_⟩
  · refine ⟨Z,fun y=>⟨rfl,rfl,rfl,rfl⟩,?_⟩
    have preserve (R:StationaryFlow C)
        (rs:ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×C=>R.eval w.1 w.2))
        (rk:C30RTod5CapActionPreservesItsLiteralShape X R)
        (rt:∀t y,tr (R.eval t y)=tr y)
        (cm:∀r t y,R.eval t (P.eval r y)=P.eval r (R.eval t y)):
        C30RTod5CapActionPreservesItsLiteralShape Z R:=by
      let e:=fun w:C×ℝ=>R.eval w.2 w.1
      have es:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ e:=
        rs.comp (contMDiff_snd.prodMk contMDiff_fst)
      have data:=the_actual_commuting_material_isometry_transports_the_stationary_generator_and_preserves_every_original_Ernst_factor_of_the_rank_one_deformed_screen
        (fun w:ℝ×C=>P.eval w.1 w.2) e (fun y u v=>X.γ y u v) ps es P.zero cm rk.2 X.Γ tr rk.1 rt
      have cov(t:ℝ)(y:C):mfderiv I₂ I₂ (R.eval t) y (X.Y y)=X.Y (R.eval t y):=by
        rw [Y y,Y (R.eval t y),map_smul]
        exact congrArg (fun v:Ω=>a • v) (data.1 t y)
      have coeff(t:ℝ)(y:C):k (R.eval t y)=k y:=by
        dsimp only [k]
        rw [rt t y,←cov t y,rk.2 t y]
      refine ⟨?_,?_⟩
      · intro t y
        change Γ (R.eval t y)=Γ y
        dsimp only [Γ]
        rw [coeff t y,rk.1 t y]
      · intro t y u v
        let J:Ω→L[ℝ]Ω:=mfderiv I₂ I₂ (R.eval t) y
        change g (R.eval t y) (J u) (J v)=g y u v
        let w₀:Ω:=X.Y y
        have cc:X.Y (R.eval t y)=J w₀:=(cov t y).symm
        have mm(x w:Ω):X.γ (R.eval t y) (J x) (J w)=X.γ y x w:=rk.2 t y x w
        let jitter:=actualAngularCapJitter s
        let compose(a b c d:ℝ):ℝ:=k y*(a-c30rTod5NativeEndRankCoefficient jitter b*(c*d))
        calc
          g (R.eval t y) (J u) (J v) =
              compose (X.γ (R.eval t y) (J u) (J v)) (X.γ (R.eval t y) (J w₀) (J w₀))
                (X.γ (R.eval t y) (J w₀) (J u)) (X.γ (R.eval t y) (J w₀) (J v)):=by
            dsimp only [g]
            rw [coeff t y,cc]
            dsimp only [compose,jitter]
            simp only [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
          _ = compose (X.γ y u v) (X.γ y w₀ w₀) (X.γ y w₀ u) (X.γ y w₀ v):=by
            rw [mm u v,mm w₀ w₀,mm w₀ u,mm w₀ v]
          _ = g y u v:=by
            dsimp only [compose,jitter,g,w₀]
            simp only [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    have pcomm(r t:ℝ)(y:C):P.eval t (P.eval r y)=P.eval r (P.eval t y):=by
      rw [←P.add,←P.add,add_comm t r]
    exact c30rTod5_the_two_actual_intrinsic_shape_isometries_of_one_cap_pay_both_physical_angular_divergences
      Z P Q a b ps qs Y W (preserve P ps pc tp pcomm) (preserve Q qs qc tq comm)
  · intro e es ei
    obtain ⟨ΓS,gS,yS,wS⟩:=X.smooth e es ei
    let A(y:Ω):Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e.symm y
    let B(y:Ω):Ω→L[ℝ]Ω:=mfderiv I₂ I₂ e (e.symm y)
    let g₀(y:Ω):Gram:=(X.γ (e.symm y)).bilinearComp (A y) (A y)
    let Y₀(y:Ω):Ω:=B y (X.Y (e.symm y))
    let pot(y:Ω):ℝ×ℝ×ℝ:=tr (e.symm y)
    have ps':ContDiffOn ℝ ∞ pot e.target:=contMDiffOn_iff_contDiffOn.mp (trS.comp_contMDiffOn ei)
    have left(y:Ω)(hy:y∈e.target)(v:Ω):A y (B y v)=v:=by
      have a:=ei.contMDiffAt (e.open_target.mem_nhds hy)
      have b:=es.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))
      have c:ContMDiffAt I₂ I₂ ∞ e.symm (e (e.symm y)):=by
        rwa [e.right_inv hy]
      have eq:(e.symm∘e:C→C)=ᶠ[𝓝 (e.symm y)] id:=
        (e.open_source.eventually_mem (e.map_target hy)).mono (fun _ h=>e.left_inv h)
      have m:=eq.mfderiv_eq (I:=I₂) (I':=I₂)
      rw [mfderiv_id] at m
      have j:=mfderiv_comp_apply (e.symm y) (c.mdifferentiableAt (by simp)) (b.mdifferentiableAt (by simp)) v
      rw [e.right_inv hy] at j
      exact j.symm.trans (DFunLike.congr_fun m v)
    have right(y:Ω)(hy:y∈e.target)(v:Ω):B y (A y v)=v:=by
      have a:=ei.contMDiffAt (e.open_target.mem_nhds hy)
      have b:=es.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))
      have eq:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 y]id:=
        (e.open_target.eventually_mem hy).mono (fun _ h=>e.right_inv h)
      have m:=eq.mfderiv_eq (I:=I₂) (I':=I₂)
      rw [mfderiv_id] at m
      have j:=mfderiv_comp_apply y (b.mdifferentiableAt (by simp)) (a.mdifferentiableAt (by simp)) v
      exact j.symm.trans (DFunLike.congr_fun m v)
    have pos(y:Ω)(hy:y∈e.target):
        0<X.Γ (e.symm y) ∧ (∀v w,g₀ y v w=g₀ y w v) ∧ ∀v,v≠0→0<g₀ y v v:=by
      obtain ⟨p,h,gp⟩:=X.positive (e.symm y)
      refine ⟨p,fun v w=>h _ _,fun v nv=>gp _ ?_⟩
      intro bad
      have t:=right y hy v
      have a₀:B y (A y v)=0:=(congrArg (fun w:Ω=>B y w) bad).trans (map_zero (B y))
      exact nv (t.symm.trans a₀)
    have smooth:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
      e.target (fun _=>s) (X.Γ∘e.symm) (fun y=>(pot y).1) (fun y=>(pot y).2.1)
      (fun y=>(pot y).2.2) g₀ Y₀ contDiffOn_const ΓS ps'.fst ps'.snd.fst ps'.snd.snd
      gS yS (fun _ _=>st) pos
    have q(y:Ω)(hy:y∈e.target):g₀ y (Y₀ y) (Y₀ y)=X.γ (e.symm y) (X.Y (e.symm y)) (X.Y (e.symm y)):=by
      change X.γ (e.symm y) (A y (B y (X.Y (e.symm y)))) (A y (B y (X.Y (e.symm y))))=_
      rw [left y hy]
    refine ⟨smooth.1.congr ?_,smooth.2.1.congr ?_,yS,wS⟩
    · intro y hy
      change k (e.symm y)*X.Γ (e.symm y)=_
      dsimp only [k,pot]
      rw [q y hy]
      rfl
    · intro y hy
      change (g (e.symm y)).bilinearComp (A y) (A y)=_
      dsimp only [g,k,pot]
      rw [q y hy]
      exact tod5RankCapRead _ (A y) (B y) _ (left y hy _) _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_two_commuting_angular_flows_preserve_their_original_canonical_sharp_cap_and_its_two_exact_density_cancellations
