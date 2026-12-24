import C30RTod6EveryGenuinePhysicalFiniteRindlerRecenteringIsAnActualSpacetimeIsometryInItsMeasuredUnitsAndTheSameMaximalImmersionChangesByItsExactSpatialDilation
import C30RTod5TheTrueFixedPhysicalMetricNormalizationKeepsTheOriginalMaximalGraphWithItsSameNormalizedUnitNormalR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4 Tod3.Recovery Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinWeak
open scoped Topology BigOperators ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

private theorem tod6_the_same_ruler_has_scale_inverse (r:ℝ)(rp:0<r)(v:E):
 c30rTod6TrueRindlerAffineScale r (c30rTod6TrueRindlerAffineScale r⁻¹ v)=v:=by
 have entry(k:ℝ)(w:E)(i:Ix4):c30rTod6TrueRindlerAffineScale k w i=(if i=0 then 1 else k)*w i:=by
   by_cases e:i=0
   · subst i; simp [c30rTod6TrueRindlerAffineScale,axisRead,eAxis,ContinuousLinearMap.smulRight_apply] <;> ring
   · simp [c30rTod6TrueRindlerAffineScale,axisRead,eAxis,ContinuousLinearMap.smulRight_apply,e,Ne.symm e]
 apply PiLp.ext;intro i
 rw [entry,entry]
 by_cases e:i=0 <;> simp [e,rp.ne',←mul_assoc]

private theorem tod6_old_metric_with_constant_annular_units (G:Cov2)(t:ℝ)(z v w:E):
 chartB (fun y=>t • G y) z v w=t*chartB G z v w:=by
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro k _
 ring

/-- The *same* geometric maximality in all recentered rectangles. The old
actual immersion with its unit normal is the only maximality input; the new
normal is written down, equals its true positive-pressure graph normal, and
its geometric trace is r times the old trace even before setting it to zero. -/
theorem c30rTod6_the_same_actual_positive_gravity_filling_pays_its_centered_metric_gauge_and_entire_future_unit_normal_from_the_original_solution_alone
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(h:MetricField M)(μ ν κ ε r:ℝ)(rp:0<r)(a b:Ω)(u:V→ℝ)(n:V→E)(x:V)
 (O W:Set E)(Oo:IsOpen O)(Wo:IsOpen W):
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 let S:=c30rTod6TrueRindlerSpatialRecenter r b
 let G:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε a
 let H:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ (ε*r) (a+ε • b)
 let j:=actualGraphTiltedRepackImmersion u
 let j':=actualGraphTiltedRepackImmersion (u∘S)
 let N:=fun y=>c30rTod6TrueRindlerAffineScale r⁻¹ (r • n (S y))
 let p:=actualGraphVerticalPhysicalSlope (u∘S)
 (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) O)→(∀z∈O,(G z).det≠0)→(∀z∈O,(G z).transpose=G z)→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>H z i k) W)→(∀z∈W,(H z).det≠0)→(∀z∈W,(H z).transpose=H z)→
 j (S x)∈O→j' x∈W→ContDiffAt ℝ ∞ u (S x)→
 IsUnit (actualGraphImmersionNativeH G j (S x)).det→chartB G (j (S x)) (n (S x)) (n (S x))= -1→
 (∀v,chartB G (j (S x)) (n (S x)) (fderiv ℝ j (S x) v)=0)→chartB G (j (S x)) (n (S x)) (eAxis 0)<0→
 0<stationaryGraphPressure H p (j' x) ∧ stationaryGraphNormalCoord H p (j' x)=N x ∧
 chartB H (j' x) (N x) (N x)= -1 ∧ (∀v,chartB H (j' x) (N x) (fderiv ℝ j' x v)=0) ∧
 chartB H (j' x) (N x) (eAxis 0)<0 ∧
 actualGraphImmersionMaximalGauge H j' N x=r*actualGraphImmersionMaximalGauge G j n (S x):=by
 intro T S G H j j' N p gS gD gY hS hD hY zO xW us gram unit orth future
 let A:Cov2:=fun y=>r⁻¹^2 • G y
 let nA:=fun y=>r • n y
 let L:=c30rTod6TrueRindlerAffineScale r
 have Td(y:E):HasFDerivAt T L y:=L.hasFDerivAt.const_add (c30rTod5LiftArmScreen b)
 obtain ⟨iso,surj,e0⟩:=c30rTod6_the_actual_affine_center_change_is_a_genuine_ambient_isometry_for_the_original_finite_time_wedge_in_its_rescaled_units_at_every_event X h μ ν κ ε r rp a b (j' x)
 change WrittenIsometryAt H A T (j' x) at iso
 change fderiv ℝ T (j' x) (eAxis 0)=eAxis 0 at e0
 obtain ⟨same,ss,sd⟩:=c30rTod6_the_two_physical_maximal_graph_writers_of_a_finite_recentering_are_literally_the_same_immersion_composed_with_its_nonsingular_spatial_reader r rp b u
 have samej:T∘j'=j∘S:=same
 have val:T (j' x)=j (S x):=congrFun samej x
 have ts:ContDiff ℝ ∞ T:=(contDiff_const (c:=c30rTod5LiftArmScreen b)).add L.contDiff
 have js:ContDiffAt ℝ ∞ j (S x):=actualAxisRepack.symm.contDiff.contDiffAt.comp _ (us.prodMk contDiffAt_id)
 have u's:ContDiffAt ℝ ∞ (u∘S) x:=us.comp x ss.contDiffAt
 have j's:ContDiffAt ℝ ∞ j' x:=actualAxisRepack.symm.contDiff.contDiffAt.comp _ (u's.prodMk contDiffAt_id)
 have scaleN: (fun y=>fderiv ℝ T (j' y) (N y))=nA∘S:=by
   funext y;rw [(Td (j' y)).fderiv]
   exact tod6_the_same_ruler_has_scale_inverse r rp _
 have one:fderiv ℝ T (j' x) (N x)=nA (S x):=congrFun scaleN x
 have chain:∀v,fderiv ℝ T (j' x) (fderiv ℝ j' x v)=fderiv ℝ j (S x) (fderiv ℝ S x v):=by
   have e:=congrArg (fun f:V→E=>fderiv ℝ f x) samej
   rw [fderiv_comp x (Td _).differentiableAt (j's.differentiableAt (by simp)),
     fderiv_comp x (js.differentiableAt (by simp)) (ss.differentiable (by simp) x)] at e
   exact fun v=>congrArg (fun m:V→L[ℝ]E=>m v) e
 have aS(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>A z i k) O:=contDiffOn_const.mul (gS i k)
 have co:r⁻¹^2≠0:=pow_ne_zero _ (inv_ne_zero rp.ne')
 have aD(z:E)(zo:z∈O):(A z).det≠0:=by
   change (r⁻¹^2 • G z).det≠0
   rw [Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ co) (gD z zo)
 have aY(z:E)(zo:z∈O):(A z).transpose=A z:=by
   change (r⁻¹^2 • G z).transpose=r⁻¹^2 • G z
   rw [Matrix.transpose_smul,gY z zo]
 obtain ⟨gj,_,_⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric G O Oo gS gD gY
 obtain ⟨aj,_,ac⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric A O Oo aS aD aY
 obtain ⟨hj,_,hc⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric H W Wo hS hD hY
 have tO:T (j' x)∈O:=val.symm ▸ zO
 have conn:=writtenIsometry_connection_map iso (hc _ xW) (ac _ tO) (hj _ xW).1 (hD _ xW)
   (aj _ tO).1 (aD _ tO) (ac _ tO).symm surj
   (fun v w b=>rest_mass_actual_written_metric_right_slot_nondegenerate A (T (j' x)) v w (isUnit_iff_ne_zero.mpr (aD _ tO)) b)
 have scale:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal G j n (S x) r⁻¹ (inv_pos.mpr rp)
   (isUnit_iff_ne_zero.mpr (gD _ zO)) (gj _ zO).1 gram
 have uu:chartB A (j (S x)) (nA (S x)) (nA (S x))= -1:=by simpa only [A,nA,inv_inv,unit] using scale.1
 have oo(v:V):chartB A (j (S x)) (nA (S x)) (fderiv ℝ j (S x) v)=0:=by simpa only [A,nA,inv_inv,orth v,mul_zero] using scale.2.1 v
 have gg:actualGraphImmersionMaximalGauge A j nA (S x)=r*actualGraphImmersionMaximalGauge G j n (S x):=by simpa only [A,nA,inv_inv] using scale.2.2
 have gu:chartB H (j' x) (N x) (N x)= -1:=by
   rw [←iso.pair,one]
   change chartB A (T (j' x)) (nA (S x)) (nA (S x)) = -1
   rw [val];exact uu
 have go(v:V):chartB H (j' x) (N x) (fderiv ℝ j' x v)=0:=by
   rw [←iso.pair,one,chain]
   change chartB A (T (j' x)) (nA (S x)) (fderiv ℝ j (S x) (fderiv ℝ S x v))=0
   rw [val];exact oo _
 have gn:chartB H (j' x) (N x) (eAxis 0)<0:=by
   rw [←iso.pair,one,e0]
   change chartB A (T (j' x)) (nA (S x)) (eAxis 0)<0
   rw [val]
   change chartB (fun y=>r⁻¹^2 • G y) (j (S x)) (r • n (S x)) (eAxis 0)<0
   rw [tod6_old_metric_with_constant_annular_units,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
   exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr rp)) (mul_neg_of_pos_of_neg rp future)
 obtain ⟨pressure,normal,_⟩:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
   H (u∘S) x (u's.differentiableAt (by simp)) (N x) (hY _ xW) (isUnit_iff_ne_zero.mpr (hD _ xW)) gu go (neg_pos.mpr gn)
 have pg:0<stationaryGraphPressure H p (j' x):=by rw [pressure];exact sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr gn))
 have near:∀ᶠ w in 𝓝 x,DifferentiableAt ℝ j' w ∧ DifferentiableAt ℝ T (j' w):=
   ((j's.of_le (by simp):ContDiffAt ℝ 1 j' x).eventually (by norm_num)).mono
      (fun w hw=>⟨hw.differentiableAt (by norm_num),(Td _).differentiableAt⟩)
 have nearS:∀ᶠ w in 𝓝 x,DifferentiableAt ℝ S w ∧ DifferentiableAt ℝ j (S w):=
   (ss.continuous.continuousAt.tendsto.eventually ((js.of_le (by simp):ContDiffAt ℝ 1 j (S x)).eventually (by norm_num))).mono
      (fun w hw=>⟨ss.differentiable (by simp) w,hw.differentiableAt (by norm_num)⟩)
 have gramA:(actualGraphImmersionNativeH A j (S x)).det≠0:=by
   have he:actualGraphImmersionNativeH A j (S x)=r⁻¹^2 • actualGraphImmersionNativeH G j (S x):=by
     ext i k;unfold actualGraphImmersionNativeH immersionMetric
     exact tod6_old_metric_with_constant_annular_units G _ _ _ _
   rw [he,Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ co) gram.ne_zero
 have geo:=kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal H A j' N T x (j's.of_le (by simp)) near iso conn
 change actualGraphImmersionMaximalGauge A (T∘j') (fun y=>fderiv ℝ T (j' y) (N y)) x=actualGraphImmersionMaximalGauge H j' N x at geo
 rw [samej,scaleN] at geo
 have spatial:=actualGraph_same_true_maximal_condition_under_spatial_rechart A j nA S x (ac _ zO) (js.of_le (by simp)) (ss.contDiffAt.of_le (by simp)) nearS oo gramA (sd x)
 exact ⟨pg,normal,gu,go,gn,geo.symm.trans (spatial.trans gg)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_positive_gravity_filling_pays_its_centered_metric_gauge_and_entire_future_unit_normal_from_the_original_solution_alone
