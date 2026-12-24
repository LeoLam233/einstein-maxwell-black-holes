import _native_ldh_flux_15.C30RSeatFluxTrueInward
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

theorem moving_apply {I A B : Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B]{f:Filter I}
    {L:I→A→L[ℝ]B}{v:I→A}{L₀:A→L[ℝ]B}{v₀:A}
    (l:Tendsto L f (𝓝 L₀))(t:Tendsto v f (𝓝 v₀)):
    Tendsto (fun i=>L i (v i)) f (𝓝 (L₀ v₀)):=by
  have ap:ContinuousAt (fun z:(A→L[ℝ]B)×A=>z.1 z.2) (L₀,v₀):=continuousAt_fst.clm_apply continuousAt_snd
  exact ap.tendsto.comp (l.prodMk_nhds t)

theorem actual_finite_face_Gram_is_continuous_in_the_tangent_map_and_the_spacetime_metric
    {I:Type*}{f:Filter I}{B:I→ChartBilinear}{B₀:ChartBilinear}
    {J:I→SpaceModel→L[ℝ]SpaceTimeModel}{J₀:SpaceModel→L[ℝ]SpaceTimeModel}
    (b:Tendsto B f (𝓝 B₀))(j:Tendsto J f (𝓝 J₀)):
    Tendsto (fun x=>actualNativeFiniteFaceGram (B x) (fun i=>J x (endUnitAxis i))) f
      (𝓝 (actualNativeFiniteFaceGram B₀ (fun i=>J₀ (endUnitAxis i)))):=by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro l
  exact moving_apply (moving_apply b (moving_apply j (v:=fun _=>endUnitAxis k) tendsto_const_nhds))
    (moving_apply j (v:=fun _=>endUnitAxis l) tendsto_const_nhds)

theorem measured_positive_Gram_of_the_real_tangent_map_is_invertible
    (B:ChartBilinear)(J:SpaceModel→L[ℝ]SpaceTimeModel)
    (sy:∀a b,B a b=B b a)(pd:∀v:SpaceModel,v≠0→0<B (J v) (J v)):
    (actualNativeFiniteFaceGram B (fun i=>J (endUnitAxis i))).det≠0:=by
  apply IsUnit.ne_zero
  apply actual_native_spin_h_det_unit _ (fun i j=>sy _ _)
  intro u ne
  let a:SpaceModel:=WithLp.toLp 2 u
  have neq:a≠0:=fun h=>ne (congrArg (fun w:SpaceModel=>w.ofLp) h)
  exact (pd a neq).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent B J a)

theorem actual_raised_face_vector_converges_from_the_unraised_physical_data
    {I:Type*}{f:Filter I}{B:I→ChartBilinear}{B₀:ChartBilinear}
    {J:I→SpaceModel→L[ℝ]SpaceTimeModel}{J₀:SpaceModel→L[ℝ]SpaceTimeModel}
    {a:I→SpaceModel→L[ℝ]ℝ}{a₀:SpaceModel→L[ℝ]ℝ}
    (b:Tendsto B f (𝓝 B₀))(j:Tendsto J f (𝓝 J₀))
    (al:∀i:Ix3,Tendsto (fun x=>a x (endUnitAxis i)) f (𝓝 (a₀ (endUnitAxis i))))
    (sy:∀u v,B₀ u v=B₀ v u)(pd:∀v:SpaceModel,v≠0→0<B₀ (J₀ v) (J₀ v)):
    Tendsto (fun x=>actualNativeFiniteFaceRaisedHeight (B x) (J x) (a x)) f
      (𝓝 (actualNativeFiniteFaceRaisedHeight B₀ J₀ a₀)):=by
  let h:=fun x=>actualNativeFiniteFaceGram (B x) (fun i=>J x (endUnitAxis i))
  let h₀:=actualNativeFiniteFaceGram B₀ (fun i=>J₀ (endUnitAxis i))
  let v:=fun x=>actualNativeFiniteFaceRaisedHeight (B x) (J x) (a x)
  let w:=actualNativeFiniteFaceRaisedHeight B₀ J₀ a₀
  have hl:Tendsto h f (𝓝 h₀):=actual_finite_face_Gram_is_continuous_in_the_tangent_map_and_the_spacetime_metric b j
  have det:h₀.det≠0:=measured_positive_Gram_of_the_real_tangent_map_is_invertible B₀ J₀ sy pd
  have rin:ContinuousAt Ring.inverse h₀.det:=by
    rw [show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det
  have hi:=(continuousAt_matrix_inv h₀ rin).tendsto.comp hl
  have ent(i k:Ix3):Tendsto (fun x=>(h x)⁻¹ i k) f (𝓝 (h₀⁻¹ i k)):=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i)) k
  have comp(i:Ix3):Tendsto (fun x=>v x i) f (𝓝 (w i)):=by
    change Tendsto (fun x=>((h x)⁻¹).mulVec (fun k=>a x (endUnitAxis k)) i) f (𝓝 ((h₀⁻¹).mulVec (fun k=>a₀ (endUnitAxis k)) i))
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using
      (((ent i 0).mul (al 0)).add ((ent i 1).mul (al 1))).add ((ent i 2).mul (al 2))
  have sm:Tendsto (fun x=>∑i:Ix3,v x i • endUnitAxis i) f (𝓝 (∑i:Ix3,w i • endUnitAxis i)):=by
    simpa only [Fin.sum_univ_three] using
      (((comp 0).smul (tendsto_const_nhds (x:=endUnitAxis 0))).add ((comp 1).smul (tendsto_const_nhds (x:=endUnitAxis 1)))).add
        ((comp 2).smul (tendsto_const_nhds (x:=endUnitAxis 2)))
  simpa only [sum_smul_endUnitAxis] using sm

#print axioms actual_raised_face_vector_converges_from_the_unraised_physical_data
end
end EMClassification.Tod3.C30RSeatFlux
