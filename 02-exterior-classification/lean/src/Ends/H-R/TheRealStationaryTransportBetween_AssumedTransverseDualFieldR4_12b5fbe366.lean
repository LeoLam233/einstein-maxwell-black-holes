import C30RSeatEndsTheSameWrittenAffineStripOfTheOriginalNullRoomCarriesThePhysicalConnectionOfItsOwnElectrovacGraphWithEqualTracesAtBothMovingCutsR5
import TOD6_OTHER_END_ACTUAL_C30R_THE_PHYSICAL_NORMAL_CONNECTION_ON_TWO_INDEPENDENT_MOVING_CORNER_FOOT_CHARTS_PAYS_THE_ACTUAL_LOGARITHMIC_BOOST_DIFFERENTIAL_AT_ANY_REAL_STATIONARY_TIME_WITHOUT_A_COMMON_ANGULAR_PERIOD_R2
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Only the actual transported line is needed. A dual field need not have been
registered on either chart. The source pairing is recovered by nondegeneracy of
the original metric; the receiving covector is measured in the actual stationary
image of this one test vector. -/
theorem the_authentic_stationary_multiplier_of_one_physical_line_has_the_difference_of_its_two_induced_original_connections_as_log_derivative
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(p p':M)
    (j K j' K':X→SpaceTimeModel)(a:X→ℝ)(x u:X)(b c:ℝ)
    (fit:j x∈(extChartAt STModel p).target)
    (dst:H.flow.eval t ((extChartAt STModel p).symm (j x))∈(extChartAt STModel p').source)
    (dj:DifferentiableAt ℝ j x)(dk:DifferentiableAt ℝ K x)(dj':DifferentiableAt ℝ j' x)(dk':DifferentiableAt ℝ K' x)
    (da:DifferentiableAt ℝ a x)(ap:0<a x)(kn:K x≠0)
    (base:(H.stationWrite t p p'∘j)=ᶠ[𝓝 x]j')
    (line:∀ᶠ z in 𝓝 x,fderiv ℝ (H.stationWrite t p p') (j z) (K z)=a z • K' z)
    (src:normCutPullNabla (coordTensor H.g p) j K x u=b • K x)
    (rec:normCutPullNabla (coordTensor H.g p') j' K' x u=c • K' x):
    fderiv ℝ (Real.log∘a) x u=b-c:=by
  classical
  let F:=H.stationWrite t p p';let D:=fderiv ℝ F (j x)
  let A:=chartB (coordTensor H.g p) (j x);let B:=chartB (coordTensor H.g p') (j' x)
  have inject:=horizon_chartB_injective_of_det (coordTensor H.g p) (j x)
    (isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p fit).ne)
  obtain ⟨n,nn⟩:∃n:SpaceTimeModel,A n (K x)≠0:=by
    by_contra! none
    apply kn;apply inject;ext v
    change A (K x) v=A 0 v
    rw [chartB_symm H.g H.lorentz p _ (K x) v,none,map_zero,zero_apply]
  let n':=a x • D n
  have plus:D (K x)=a x • K' x:=line.self_of_nhds
  have iso:=H.stationWrite_isometry t p p' fit dst
  have pair:B (D n) (D (K x))=A n (K x):=by
    have h:=iso.pair n (K x)
    change chartB (coordTensor H.g p') (F (j x)) (D n) (D (K x))=A n (K x) at h
    rwa [show F (j x)=j' x from base.self_of_nhds] at h
  have test:B n' (K' x)=A n (K x):=by
    rw [plus,map_smul,smul_eq_mul] at pair
    change B (a x • D n) (K' x)=A n (K x)
    simpa only [map_smul,smul_apply,smul_eq_mul] using (show a x * B (D n) (K' x)=A n (K x) from pair)
  have minus:D n=(a x)⁻¹ • n':=by change D n=(a x)⁻¹ • (a x • D n);rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
  have raw:=H.the_original_stationary_connection_on_the_two_moving_true_normal_frames_gives_the_logarithmic_boost_differential_as_the_source_normal_connection_minus_the_exact_angular_pullback_of_the_receiving_one
    t p p' j K (fun _=>n) j' K' (fun _=>n') id a x u fit dst dj dk differentiableAt_id dj' dk' da ap base line minus (test.trans_ne nn)
  have ident:fderiv ℝ (id:X→X) x u=u:=by rw [fderiv_id];rfl
  change fderiv ℝ (Real.log∘a) x u = A n (normCutPullNabla (coordTensor H.g p) j K x u)/A n (K x) -
    B n' (normCutPullNabla (coordTensor H.g p') j' K' x (fderiv ℝ (id:X→X) x u))/B n' (K' x) at raw
  rw [ident,src,rec,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_cancel_right₀ _ nn,mul_div_cancel_right₀ _ (test.trans_ne nn)] at raw
  exact raw

theorem native_affine_connection_on_an_actual_cut_in_the_chosen_gauge
    {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (g:Cov2)(J K:(ℝ×Y)→SpaceTimeModel)(β:(ℝ×Y)→(ℝ×Y)→L[ℝ]ℝ)
    (h:X→ℝ)(P:X→Y)(l:X→ℝ)(x u:X)
    (hs:DifferentiableAt ℝ h x)(ps:DifferentiableAt ℝ P x)(ls:DifferentiableAt ℝ l x)(ln:l x≠0)
    (js:DifferentiableAt ℝ J (h x,P x))(ks:DifferentiableAt ℝ K (h x,P x))
    (norm:∀b:ℝ×Y,normCutPullNabla g J K (h x,P x) b=β (h x,P x) b • K (h x,P x)):
    let enter:=fun z:X=>(h z,P z);let L:=fun z:X=>l z • K (enter z)
    normCutPullNabla g (J∘enter) L x u=
      (β (enter x) (fderiv ℝ h x u,fderiv ℝ P x u)+fderiv ℝ (Real.log∘l) x u) • L x:=by
  intro enter L
  have de:HasFDerivAt enter ((fderiv ℝ h x).prod (fderiv ℝ P x)) x:=hs.hasFDerivAt.prodMk ps.hasFDerivAt
  have ds:=de.differentiableAt
  have pull:normCutPullNabla g (J∘enter) (K∘enter) x u=β (enter x) (fderiv ℝ h x u,fderiv ℝ P x u) • K (enter x):=by
    rw [← show normCutPullNabla g J K (enter x) (fderiv ℝ h x u,fderiv ℝ P x u)=_ from norm _]
    unfold normCutPullNabla
    rw [fderiv_comp x ks ds,fderiv_comp x js ds,de.fderiv];rfl
  have jet: fderiv ℝ (Real.log∘l) x u=(l x)⁻¹*fderiv ℝ l x u:=by
    have dn:HasFDerivAt (Real.log∘l) ((l x)⁻¹ • fderiv ℝ l x) x:=(Real.hasDerivAt_log ln).comp_hasFDerivAt x ls.hasFDerivAt
    rw [dn.fderiv];rfl
  change normCutPullNabla g (J∘enter) (fun z=>l z • (K∘enter) z) x u=_
  rw [WedgeEdge.original_normal_pull_covariant_smul g (J∘enter) (K∘enter) l x u ls (ks.comp x ds),pull]
  change (fderiv ℝ l x u) • K (enter x)+l x • ((β (enter x) (fderiv ℝ h x u,fderiv ℝ P x u)) • K (enter x))= (_+fderiv ℝ (Real.log∘l) x u) • (l x • K (enter x))
  rw [jet,smul_smul,smul_smul,←add_smul];congr 1;field_simp [ln] <;> ring

/-- The true stationary image is normally *not* the old selected cut at the
receiving angle. Move the receiver along the same actual affine ray to the old
cut. The variation of the moving time enters precisely the zero radial slot
of the physical connection, so the formula uses only the angular derivative.
The gauge l is allowed either sign (one given nonvanishing observer reading);
the true stationary multiplier itself is positive. -/
theorem the_logarithmic_gain_in_a_true_stationary_translation_to_a_moving_height_is_the_source_angular_connection_minus_its_actual_receiving_pullback_on_the_original_cut
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(p:M)
    (J K:(ℝ×Y)→SpaceTimeModel)(β:(ℝ×Y)→(ℝ×Y)→L[ℝ]ℝ)(h d:Y→ℝ)(P:Y→Y)(l a:Y→ℝ)(x u:Y)
    (hs:DifferentiableAt ℝ h x)(ht:DifferentiableAt ℝ h (P x))(ds:DifferentiableAt ℝ d x)(ps:DifferentiableAt ℝ P x)
    (ls:DifferentiableAt ℝ l x)(ltg:DifferentiableAt ℝ l (P x))(ln:l x≠0)(lp:l (P x)≠0)
    (as₀:DifferentiableAt ℝ a x)(pos:0<a x)
    (fit:J (h x,x)∈(extChartAt STModel p).target)
    (dst:H.flow.eval s ((extChartAt STModel p).symm (J (h x,x)))∈(extChartAt STModel p).source)
    (ksrc:K (h x,x)≠0)(jf:DifferentiableAt ℝ J (h x,x))(kf:DifferentiableAt ℝ K (h x,x))
    (jr:DifferentiableAt ℝ J (d x,P x))(kr:DifferentiableAt ℝ K (d x,P x))
    (norm₀:∀v:ℝ×Y,normCutPullNabla (coordTensor H.g p) J K (h x,x) v=β (h x,x) v • K (h x,x))
    (norm₁:∀v:ℝ×Y,normCutPullNabla (coordTensor H.g p) J K (d x,P x) v=β (d x,P x) v • K (d x,P x))
    (fromCut:∀b:ℝ,β (h x,x) (b,u)=β (h x,x) (0,u))
    (across:∀b:ℝ,β (d x,P x) (b,fderiv ℝ P x u)=β (h (P x),P x) (0,fderiv ℝ P x u))
    (cover:∀ᶠ y in 𝓝 x,H.stationWrite s p p (J (h y,y))=J (d y,P y))
    (line:∀ᶠ y in 𝓝 x,fderiv ℝ (H.stationWrite s p p) (J (h y,y)) (l y • K (h y,y))=a y • (l (P y) • K (d y,P y))):
    let η:=fun y:Y=> (β (h y,y)).comp ((0:Y→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Y))+fderiv ℝ (Real.log∘l) y
    fderiv ℝ (Real.log∘a) x u=η x u-η (P x) (fderiv ℝ P x u):=by
  intro η
  let g:=coordTensor H.g p;let f₀:=fun y:Y=>(h y,y);let f₁:=fun y:Y=>(d y,P y)
  let j₀:=J∘f₀;let j₁:=J∘f₁;let k₀:=fun y:Y=>l y • K (f₀ y);let k₁:=fun y:Y=>l (P y) • K (f₁ y)
  have f₀d:DifferentiableAt ℝ f₀ x:=hs.prodMk differentiableAt_id
  have f₁d:DifferentiableAt ℝ f₁ x:=ds.prodMk ps
  have zero:=native_affine_connection_on_an_actual_cut_in_the_chosen_gauge g J K β h id l x u hs differentiableAt_id ls ln jf kf norm₀
  have one:=native_affine_connection_on_an_actual_cut_in_the_chosen_gauge g J K β d P (l∘P) x u ds ps (ltg.comp x ps) lp jr kr norm₁
  have du:fderiv ℝ (id:Y→Y) x u=u:=by rw [fderiv_id];rfl
  change normCutPullNabla g j₀ k₀ x u=(β (h x,x) (fderiv ℝ h x u,fderiv ℝ (id:Y→Y) x u)+fderiv ℝ (Real.log∘l) x u) • k₀ x at zero
  rw [du,fromCut] at zero
  have ηd:DifferentiableAt ℝ (Real.log∘l) (P x):=(Real.differentiableAt_log lp).comp _ ltg
  have der:fderiv ℝ (Real.log∘(l∘P)) x u=fderiv ℝ (Real.log∘l) (P x) (fderiv ℝ P x u):=by
    change fderiv ℝ ((Real.log∘l)∘P) x u=_
    rw [fderiv_comp x ηd ps];rfl
  change normCutPullNabla g j₁ k₁ x u=(β (d x,P x) (fderiv ℝ d x u,fderiv ℝ P x u)+fderiv ℝ (Real.log∘(l∘P)) x u) • k₁ x at one
  rw [across,der] at one
  exact the_authentic_stationary_multiplier_of_one_physical_line_has_the_difference_of_its_two_induced_original_connections_as_log_derivative H s p p j₀ k₀ j₁ k₁ a x u (η x u) (η (P x) (fderiv ℝ P x u)) fit dst
    (DifferentiableAt.comp (f:=f₀) (g:=J) x jf f₀d) (ls.smul (DifferentiableAt.comp (f:=f₀) (g:=K) x kf f₀d)) (jr.comp x f₁d) ((ltg.comp x ps).smul (kr.comp x f₁d))
    as₀ pos (smul_ne_zero ln ksrc) cover line zero one

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_logarithmic_gain_in_a_true_stationary_translation_to_a_moving_height_is_the_source_angular_connection_minus_its_actual_receiving_pullback_on_the_original_cut
