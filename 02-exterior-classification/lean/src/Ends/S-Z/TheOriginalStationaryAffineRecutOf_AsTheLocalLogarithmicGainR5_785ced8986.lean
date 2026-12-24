import C30RSeatEndsTheRealStationaryTransportBetweenVariableOriginalAffineCutsHasItsOwnLogarithmicMultiplierDifferentialWithNoAssumedTransverseDualFieldR4
import C30RSeatEndsTheSameLocalOriginalObserverOnTheGivenOrdinaryCutTracksTheTrueStationaryMovingHeightAndTheExactSlopeOfItsMeasuredAffineRecutInItsOwnParallelFieldR3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem exactSameWrittenConnection {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (g:Cov2){j l j' l':E→SpaceTimeModel}{x:E}(src:j=ᶠ[𝓝 x]j')(vel:l=ᶠ[𝓝 x]l')(u:E):
    normCutPullNabla g j l x u=normCutPullNabla g j' l' x u:=by
  unfold normCutPullNabla;rw [src.fderiv_eq,vel.fderiv_eq,src.self_of_nhds,vel.self_of_nhds]

/-- A strip price is *not* an input: this is the original ordinary room,
original cut/observer mark, and its original stationary transport.
The covector has a specified physical meaning at every source point, so
the right side can subsequently be changed to any other chart of the
same cut without assuming a global covector. -/
theorem the_genuine_local_stationary_affine_recut_in_an_original_normalized_ordinary_horizon_chart_has_the_exact_covariant_log_speed_law_for_its_own_observer_mark
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(hp:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p)
    (f:(ℝ×ℝ)→ℝ)(f0:f 0=0)(fs:ContDiffAt ℝ ∞ f 0)
    (n:OriginalOneSheetWidePlane→ℝ)(n0:n 0≠0)(ns:ContDiffAt ℝ ∞ n 0):
    let Y:=ℝ×ℝ;let E:=OriginalOneSheetWidePlane;let j:=fun z:E=>A.trueAffineExtendedRoom (z,0)
    let v:=fun z:E=>fderiv ℝ j z ((1:ℝ),(0:Y));let F:=fun y:Y=>(f y,y)
    let J:=j∘F;let K:=fun y:Y=>(n (F y))⁻¹ • v (F y)
    let mark:=fun y:Y=>phaseScale (n (F y))⁻¹ (phaseOut p (j (F y),v (F y)))
    let P:=fun z:E=>(A.read (H.flow.eval z.1 (A.actualTimeAngleSweep (0,z.2)))).2.1
    ∃(η:Y→Y→L[ℝ]ℝ)(τ a:E→ℝ),
      (∀ᶠ y:Y in 𝓝 0,K y≠0 ∧ ∀b:Y,normCutPullNabla (coordTensor H.g p) J K y b=η y b • K y) ∧
      ∀ᶠ z:E in 𝓝 0,0<a z ∧ ActualAffineRead H (H.stationaryPhase z.1 (mark z.2)) (mark (P z)) (τ z,a z) ∧
        let Ps:=fun y:Y=>P (z.1,y)
        HasFDerivAt (fun y:Y=>Real.log (a (z.1,y)))
          (η z.2-(η (P z)).comp (fderiv ℝ Ps z.2)) z.2:=by
  classical
  intro Y E j v F J₀ K₀ mark P
  obtain ⟨r,a,ψ,W,β,_,_,cal,inv,wo,w0,affine,horiz,trace,geom⟩:=
    each_preselected_ordinary_physical_room_of_the_original_horizon_has_its_own_maximal_affine_position_velocity_and_angle_connection_with_all_variable_cut_traces H p hp A
  let u:=fun z:E=>(ψ (z.2,z.1),z.2);let J:=j∘u;let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
  let h:=r∘F;let l:=fun y:Y=>a (F y)/n (F y)
  obtain ⟨d,α,τ,d0,α0,P0,h0,ds,Ps,αs,hs,ls,l0,marked,moved⟩:=
    an_original_observer_normalization_on_a_true_native_cut_reads_both_the_exact_stationary_image_and_its_relative_affine_clock_on_the_same_receiver H p hp A f f0 fs n n0 ns r a ψ cal inv
      (geom.mono (fun z q=>⟨q.2.1,q.2.2.1,q.2.2.2.2.2.2⟩))
  let V:=fun y:Y=>(h y,y);let D:=fun z:E=>(d z,P z)
  have v0:V 0=0:=Prod.ext h0 rfl
  have vs:ContDiffAt ℝ (1+1) V 0:=hs.prodMk contDiffAt_id
  have vt:Tendsto V (𝓝 (0:Y)) (𝓝 0):=v0 ▸ vs.continuousAt.tendsto
  have pt:Tendsto P (𝓝 (0:E)) (𝓝 0):=P0 ▸ Ps.continuousAt.tendsto
  have dθ:D 0=0:=Prod.ext d0 P0
  have dt:Tendsto D (𝓝 (0:E)) (𝓝 0):=by
    have pD:Tendsto D (𝓝 (0:E)) (𝓝 (D 0)):=(ds.continuousAt.prodMk Ps.continuousAt).tendsto
    rwa [dθ] at pD
  obtain ⟨ε,ep,inside⟩:=Metric.mem_nhds_iff.mp (wo.mem_nhds w0)
  have ballAt(t:ℝ)(y:Y): (t,y)∈ball (0:E) ε ↔ |t|<ε ∧ ‖y‖<ε:=by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  have segment(y:Y)(a b s:ℝ)(la:(a,y)∈ball (0:E) ε)(lb:(b,y)∈ball (0:E) ε)(m:s∈Icc a b):(s,y)∈W:=by
    obtain ⟨aa,al⟩:=(ballAt a y).mp la
    have bb:=((ballAt b y).mp lb).1
    apply inside;apply (ballAt s y).mpr
    exact ⟨abs_lt.mpr ⟨(abs_lt.mp aa).1.trans_le m.1,m.2.trans_lt (abs_lt.mp bb).2⟩,al⟩
  let hslot: Y→L[ℝ] E:=(0:Y→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Y)
  let η:=fun y:Y=>(β (V y)).comp hslot+fderiv ℝ (Real.log∘l) y
  let sourceJ:=J∘V;let sourceK:=fun x:Y=>l x • K (V x)
  have field:sourceK=ᶠ[𝓝 (0:Y)]K₀:=marked.mono (fun _ m=>m.2.1)
  have shape:sourceJ=ᶠ[𝓝 (0:Y)]J₀:=marked.mono (fun _ m=>m.1)
  have old:∀ᶠ y:Y in 𝓝 0,V y∈ball (0:E) ε ∧ l y≠0 ∧ DifferentiableAt ℝ h y ∧ DifferentiableAt ℝ l y ∧
      J (V y)∈(extChartAt STModel p).target ∧ DifferentiableAt ℝ J (V y) ∧ DifferentiableAt ℝ K (V y) ∧ K (V y)≠0:=by
    filter_upwards [vt.eventually (ball_mem_nhds _ ep),ls.continuousAt.eventually_ne l0,hs.eventually (by decide),ls.eventually (by decide),vt.eventually geom] with y ball hn sh sl actual
    change ContDiffAt ℝ (1+1) h y at sh
    change ContDiffAt ℝ (1+1) l y at sl
    obtain ⟨_,_,fit,ju,ku,kn,_⟩:=actual
    exact ⟨ball,hn,sh.differentiableAt (by norm_num),sl.differentiableAt (by norm_num),fit,ju.differentiableAt (by norm_num),ku.differentiableAt (by norm_num),kn⟩
  refine ⟨η,τ,α,?_,?_⟩
  · filter_upwards [old,eventually_eventually_nhds.mpr shape,eventually_eventually_nhds.mpr field] with y source sJ sK
    obtain ⟨bb,nn,dh,dl,_,dj,dk,nk⟩:=source
    refine ⟨sK.self_of_nhds ▸ smul_ne_zero nn nk,?_⟩
    intro w
    rw [←exactSameWrittenConnection (coordTensor H.g p) sJ sK w,←sK.self_of_nhds]
    have pull:=native_affine_connection_on_an_actual_cut_in_the_chosen_gauge (coordTensor H.g p) J K β h id l y w dh differentiableAt_id dl nn dj dk (affine _ (inside bb))
    have ident:fderiv ℝ (id:Y→Y) y w=w:=by rw [fderiv_id];rfl
    have same (s:ℝ) (m:s∈Icc (h y) (h y)):(s,y)∈W:=by
      have eq:s=h y:=le_antisymm m.2 m.1
      rw [eq];exact inside bb
    change normCutPullNabla (coordTensor H.g p) sourceJ sourceK y w=(β (h y,y) (fderiv ℝ h y w,fderiv ℝ (id:Y→Y) y w)+fderiv ℝ (Real.log∘l) y w) • sourceK y at pull
    rw [ident,trace y (h y) (h y) le_rfl same w _ 0] at pull
    exact pull
  let pr:Tendsto (Prod.snd:E→Y) (𝓝 0) (𝓝 0):=continuous_snd.tendsto _
  filter_upwards [pr.eventually old,pt.eventually old,dt.eventually (ball_mem_nhds _ ep),dt.eventually geom,
    ds.eventually (by decide),Ps.eventually (by decide),αs.eventually (by decide),eventually_eventually_nhds.mpr moved] with z z₀ z₁ ball room ddf dp da move
  change ContDiffAt ℝ (1+1) d z at ddf
  change ContDiffAt ℝ (1+1) P z at dp
  change ContDiffAt ℝ (1+1) α z at da
  let θ:Y→E:=fun y:Y=>(z.1,y)
  have θs:ContDiff ℝ ∞ θ:=contDiff_const.prodMk contDiff_id
  have θt:Tendsto θ (𝓝 z.2) (𝓝 z):=θs.continuous.tendsto _
  let P':=P∘θ;let d':=d∘θ;let α':=α∘θ
  have dP:DifferentiableAt ℝ P' z.2:=(dp.differentiableAt (by norm_num)).comp z.2 (θs.contDiffAt.differentiableAt (by simp))
  have dd:DifferentiableAt ℝ d' z.2:=(ddf.differentiableAt (by norm_num)).comp z.2 (θs.contDiffAt.differentiableAt (by simp))
  have dα:DifferentiableAt ℝ α' z.2:=(da.differentiableAt (by norm_num)).comp z.2 (θs.contDiffAt.differentiableAt (by simp))
  have image:=move.self_of_nhds
  refine ⟨image.1,image.2.1,?_⟩
  change HasFDerivAt (Real.log∘α') (η z.2-(η (P z)).comp (fderiv ℝ P' z.2)) z.2
  have positiveAt:0<α' z.2:=image.1
  have logDiff:DifferentiableAt ℝ (Real.log∘α') z.2:=(Real.differentiableAt_log positiveAt.ne').comp z.2 dα
  have linear:fderiv ℝ (Real.log∘α') z.2=η z.2-(η (P z)).comp (fderiv ℝ P' z.2):=by
    apply ContinuousLinearMap.ext
    intro w
    have through(b:ℝ):β (d z,P z) (b,fderiv ℝ P' z.2 w)=β (h (P z),P z) (0,fderiv ℝ P' z.2 w):=by
      rcases le_total (d z) (h (P z)) with lo|lo
      · exact trace (P z) _ _ lo (fun s hs=>segment (P z) _ _ s ball z₁.1 hs) _ b 0
      · exact (trace (P z) _ _ lo (fun s hs=>segment (P z) _ _ s z₁.1 ball hs) _ 0 b).symm
    obtain ⟨za,zn,h₀,l₀,fit,jr,kr,kn⟩:=z₀
    obtain ⟨_,zn₁,h₁,l₁,_⟩:=z₁
    obtain ⟨_,_,_,sj,sk,_⟩:=room
    have loc:=θt.eventually move
    have row:=the_logarithmic_gain_in_a_true_stationary_translation_to_a_moving_height_is_the_source_angular_connection_minus_its_actual_receiving_pullback_on_the_original_cut H z.1 p J K β h d' P' l α' z.2 w h₀ h₁ dd dP l₀ l₁ zn zn₁ dα image.1 fit image.2.2.1 kn jr kr (sj.differentiableAt (by norm_num)) (sk.differentiableAt (by norm_num)) (affine _ (inside za)) (affine _ (inside ball))
      (fun b=>trace z.2 (h z.2) (h z.2) le_rfl (fun s hs=>by have es:s=h z.2:=le_antisymm hs.2 hs.1;rw [es];exact inside za) w b 0)
      through (loc.mono (fun _ t=>t.2.2.2.1)) (loc.mono (fun _ t=>t.2.2.2.2))
    exact row
  rw [←linear]
  exact logDiff.hasFDerivAt

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_local_stationary_affine_recut_in_an_original_normalized_ordinary_horizon_chart_has_the_exact_covariant_log_speed_law_for_its_own_observer_mark
