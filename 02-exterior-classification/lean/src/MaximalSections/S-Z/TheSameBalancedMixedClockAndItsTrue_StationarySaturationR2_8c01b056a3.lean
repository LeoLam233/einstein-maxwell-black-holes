import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_TRANSPORT_OF_A_TRUE_BALANCED_PHYSICAL_COFRAME_PRESERVES_ITS_ENTIRE_DUAL_FUTURE_CONE_AND_THE_EXACT_TWO_COVECTORS_OF_THE_RADIAL_AND_TIME_READERS_AT_EVERY_REAL_TIME_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_BALANCED_PHYSICAL_END_FRAME_AND_TWO_READERS_REBASE_INTO_THE_ORIGINAL_SCALED_MATCHING_CHART_WITH_A_UNIFORM_MODEL_CONDITION_NUMBER_INDEPENDENT_OF_RADIUS_AND_STATIONARY_TIME_R3

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- A single verified cone aperture at the same physical balanced
diagonal is exactly the aperture at every arbitrary original time,
measured in the transported chart. It pays the actual matching input
on the full open stationary saturation, not just on a diagonal cut.
No bound on the time shift or the original coordinate Jacobian is used. -/
theorem c30rTod5_the_actual_mixed_balanced_diagonal_clock_prices_pay_its_whole_counted_deep_original_saturation
    (D:RestActualOriginalPhysicalEndReceipt H τ) {Y E:Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I:SpaceTimeModel≃L[ℝ]E)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y))
    (w b C:ℝ) (wp:0<w) (bp:0<b) (Cp:0<C)
    (t ρ:M→ℝ) (p₀:ℝ→Y→H.actualOutsideOpen)
    (aff:∀ p∈H.outside,∀s,t (H.flow.eval s p)=s+t p ∧ ρ (H.flow.eval s p)=ρ p)
    (depth:∀p:H.actualOutsideOpen,ρ p.val=Real.exp (-(e (H.actualOrbitProjection p)).1))
    (cover:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈e.source→
      Real.exp (-(e (H.actualOrbitProjection p)).1)<w→
      ∃ r∈Ioo (0:ℝ) w,∃ y:Y,∃s:ℝ,p.val=H.flow.eval s (p₀ r y).val)
    (paid:∀r∈Ioo (0:ℝ) w,∀ y:Y,
      let p:=(p₀ r y).val
      let l := fun q:M=> -Real.log (ρ q)
      ContMDiffAt STModel RModel ∞ t p ∧ ContMDiffAt STModel RModel ∞ l p ∧
      ∃ F:E→M,F 0=p ∧ MDifferentiableAt 𝓘(ℝ,E) STModel F 0 ∧
        let J:=mfderiv 𝓘(ℝ,E) STModel F 0
        let T:=fderiv ℝ (t∘F) 0
        let L:=fderiv ℝ (l∘F) 0
        Bijective J ∧ T≠0 ∧
        Metric.ball T (b*‖T‖)⊆{a:E→L[ℝ]ℝ|∀v:E,FutureCausal H.g H.timeDirection (F 0) (J v)→0<a v} ∧
        ‖L‖≤C*‖T‖) :
    let U : Set (OrbitSpace H.flow H.outside):={q|q∈e.source ∧ Real.exp (-(e q).1)<w}
    ∃ A:C30RTod5ActualDeepEndClock D U (fun q=>(e q).1),
      A.t=t ∧ A.ell=(fun q=> -Real.log (ρ q)) := by
  intro U
  let l:=fun q:M=> -Real.log (ρ q)
  let Z := (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
  have Zp : 0<Z := by dsimp [Z];positivity
  have leaf : ∀ (p:H.actualOutsideOpen),H.actualOrbitProjection p∈U→
      ContMDiffAt STModel RModel ∞ t p.val ∧ ContMDiffAt STModel RModel ∞ l p.val ∧
      (∀ v:TVec p.val,FutureCausal H.g H.timeDirection p.val v→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v)) ∧
      ∃ W:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let T:=fderiv ℝ (actualGraphWriteOwnEndClock p.val W t) 0
        let R:=fderiv ℝ (actualGraphWriteOwnEndClock p.val W l) 0
        Metric.ball T ((b/Z)*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p.val W ∧ ‖R‖≤(C*Z)*‖T‖ := by
    intro p P
    obtain ⟨r,rr,y,s,point⟩:=cover p P.1 P.2
    obtain ⟨ts,ls,F,F₀,Fs,bi,Tnz,openT,ratio⟩:=paid r rr y
    let q:=p₀ r y
    have Tq : ContMDiffAt STModel RModel ∞ t (F 0) := F₀.symm ▸ ts
    have Lq : ContMDiffAt STModel RModel ∞ l (F 0) := F₀.symm ▸ ls
    let G:=H.flow.eval s∘F
    have g₀ : G 0=p.val := (congrArg (H.flow.eval s) F₀).trans point.symm
    have Gs:MDifferentiableAt 𝓘(ℝ,E) STModel G 0 :=
      ((H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)).comp 0 Fs
    have rev:H.flow.eval (-s) (G 0)=F 0 := by change H.flow.eval (-s) (H.flow.eval s (F 0))=_;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
    let t':=fun p:M=>t (H.flow.eval (-s) p)+s
    let l':=l∘H.flow.eval (-s)
    have ts' : ContMDiffAt STModel RModel ∞ t' (G 0) := by
      have h:ContMDiffAt STModel RModel ∞ t (H.flow.eval (-s) (G 0)):=rev.symm ▸ Tq
      exact (h.comp (G 0) (H.metric_stationary (-s)).1.contMDiffAt).add contMDiffAt_const
    have ls' : ContMDiffAt STModel RModel ∞ l' (G 0) := by
      have h:ContMDiffAt STModel RModel ∞ l (H.flow.eval (-s) (G 0)):=rev.symm ▸ Lq
      exact h.comp (G 0) (H.metric_stationary (-s)).1.contMDiffAt
    have nei:H.outside∈𝓝 (G 0) := H.actualOutsideOpen.isOpen.mem_nhds (g₀.symm ▸ p.property)
    have tr:t=ᶠ[𝓝 (G 0)]t' := by
      filter_upwards [nei] with x X
      have hx:= (aff x X (-s)).1
      change t x=t (H.flow.eval (-s) x)+s
      rw [hx]
      ring
    have lr:l=ᶠ[𝓝 (G 0)]l' := by
      filter_upwards [nei] with x X
      change -Real.log (ρ x)= -Real.log (ρ (H.flow.eval (-s) x))
      rw [(aff x X (-s)).2]
    have Ts : ContMDiffAt STModel RModel ∞ t (G 0) := ts'.congr_of_eventuallyEq tr
    have Ls : ContMDiffAt STModel RModel ∞ l (G 0) := ls'.congr_of_eventuallyEq lr
    have tf : DifferentiableAt ℝ (t∘F) 0 :=
      (mdifferentiableAt_iff_differentiableAt.mp ((Tq.mdifferentiableAt (by simp)).comp 0 Fs))
    obtain ⟨_,_,_,Jpush,cone,readT,readL,price⟩ :=
      H.the_actual_stationary_transport_of_the_balanced_physical_frame_keeps_the_whole_original_future_covector_cone_and_the_written_log_time_and_radius_at_arbitrary_translation
        F Fs t l tf s
    let J := mfderiv 𝓘(ℝ,E) STModel G 0
    have Jbi : Bijective J := by
      let f:=H.flow.eval s
      let g:=H.flow.eval (-s)
      let L : SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel f (F 0)
      let L':SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel g (f (F 0))
      have inv : g∘f=(id:M→M) := by
        funext x
        change H.flow.eval (-s) (H.flow.eval s x)=x
        rw [←H.flow.add,neg_add_cancel,H.flow.zero]
      have Dg : MDifferentiableAt STModel STModel g (f (F 0)) :=
        (H.metric_stationary (-s)).1.contMDiffAt.mdifferentiableAt (by simp)
      have Df : MDifferentiableAt STModel STModel f (F 0) :=
        (H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
      have d := mfderiv_comp (I:=STModel) (I':=STModel) (I'':=STModel) (F 0) Dg Df
      rw [inv,mfderiv_id] at d
      have di : L'.comp L=ContinuousLinearMap.id ℝ SpaceTimeModel := d.symm
      have li : Injective L := by
        intro a b ab
        have eq : (L'.comp L) a=(L'.comp L) b:=congrArg L' ab
        rw [di] at eq
        exact eq
      have bL : Bijective L := ⟨li,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp li⟩
      have same : (J:E→SpaceTimeModel)= (L:SpaceTimeModel→SpaceTimeModel) ∘
          (mfderiv 𝓘(ℝ,E) STModel F 0 : E→L[ℝ]SpaceTimeModel) := funext Jpush
      rw [same]
      exact bL.comp bi
    have eT : fderiv ℝ (t∘G) 0=fderiv ℝ (t'∘G) 0 := (tr.comp_tendsto Gs.continuousAt).fderiv_eq
    have eL : fderiv ℝ (l∘G) 0=fderiv ℝ (l'∘G) 0 := (lr.comp_tendsto Gs.continuousAt).fderiv_eq
    have cn : Metric.ball (fderiv ℝ (t∘G) 0) (b*‖fderiv ℝ (t∘G) 0‖)⊆
        {a:E→L[ℝ]ℝ|∀v:E,FutureCausal H.g H.timeDirection (G 0) (J v)→0<a v} := by
      rw [eT];exact ((price b C).mpr ⟨openT,ratio⟩).1
    have rg : ‖fderiv ℝ (l∘G) 0‖≤C*‖fderiv ℝ (t∘G) 0‖ := by
      rw [eL,eT];exact ((price b C).mpr ⟨openT,ratio⟩).2
    let V:=fderiv ℝ (t∘G) 0
    have nz : V≠0 := by
      change fderiv ℝ (t∘G) 0≠0
      rw [eT,readT]
      exact Tnz
    have positive : ∀v:TVec (G 0),FutureCausal H.g H.timeDirection (G 0) v→
         0<actualStationaryRealTangent (mfderiv STModel RModel t (G 0) v) := by
      intro v Vv
      obtain ⟨u,uv⟩:=Jbi.surjective v
      have m : V∈Metric.ball V (b*‖V‖) := Metric.mem_ball_self (mul_pos bp (norm_pos_iff.mpr nz))
      have pos := cn m u (uv.symm ▸ Vv)
      have da : V u=actualStationaryRealTangent (mfderiv STModel RModel t (G 0) (J u)) :=
        congrArg (fun K:E→L[ℝ]ℝ=>K u) (show fderiv ℝ (t∘G) 0=(mfderiv STModel RModel t (G 0)).comp J from
          (mfderiv_eq_fderiv.symm.trans (mfderiv_comp 0 (Ts.mdifferentiableAt (by simp)) Gs)))
      rw [uv] at da
      exact da ▸ pos
    obtain ⟨W,_,_,_,_,_,cone',ratio'⟩ :=
      H.the_physical_balanced_end_frame_generates_its_own_scaled_native_chart_and_the_uniform_dual_clock_aperture_and_radial_ratio_used_in_the_actual_global_time_matching
        I G Gs t l (Ts.mdifferentiableAt (by simp)) (Ls.mdifferentiableAt (by simp)) b C bp Cp Jbi cn rg
    exact ⟨g₀ ▸ Ts,g₀ ▸ Ls,g₀ ▸ positive,W,show _ from g₀ ▸ cone',show _ from g₀ ▸ ratio'⟩
  let A := c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs D U (fun q=>(e q).1)
    t l (b/Z) (C*Z) (div_pos bp Zp) (mul_pos Cp Zp)
    (fun p _=>by change -Real.log (ρ p.val)=(e (H.actualOrbitProjection p)).1;rw [depth,Real.log_exp,neg_neg])
    (fun p _ s=>(aff p.val p.property s).1) leaf
  exact ⟨A,rfl,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_balanced_diagonal_clock_prices_pay_its_whole_counted_deep_original_saturation
