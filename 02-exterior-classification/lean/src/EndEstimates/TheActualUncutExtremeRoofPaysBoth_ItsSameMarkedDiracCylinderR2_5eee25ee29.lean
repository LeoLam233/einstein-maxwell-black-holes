import C30RTod6TheSameFixedAlphaRoofHasItsFullSubcriticalJetsOnEveryPrescribedCompactPositiveRatioAndAngularChart
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic C30RSeatEnds
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "W" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "CI" => RModel.prod I₂

private theorem onePhysicalRoofCutSecondNF (f:W→ℝ)(x:W)(i j:Ix3)
    (ds:DifferentiableAt ℝ (fderiv ℝ f) x):
    |normCutSpatialPartial (fun z=>normCutSpatialPartial f z i) x j|≤
       ‖fderiv ℝ (fderiv ℝ f) x‖:=by
  have eq:fderiv ℝ (fun y=>fderiv ℝ f y (endUnitAxis i)) x=
       (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).comp (fderiv ℝ (fderiv ℝ f) x):=
    ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).hasFDerivAt.comp x ds.hasFDerivAt).fderiv
  unfold normCutSpatialPartial
  rw [eq]
  let T:=fderiv ℝ (fderiv ℝ f) x
  change |T (endUnitAxis j) (endUnitAxis i)|≤‖T‖
  rw [←Real.norm_eq_abs]
  exact ((T (endUnitAxis j)).le_opNorm (endUnitAxis i)).trans
    (by simpa only [horizon_appendix_endUnitAxis_norm,mul_one] using (show ‖T (endUnitAxis j)‖*‖endUnitAxis i‖≤‖T‖ from by
        rw [horizon_appendix_endUnitAxis_norm,mul_one];simpa only [horizon_appendix_endUnitAxis_norm,mul_one] using T.le_opNorm (endUnitAxis j)))

/-- The original logarithmic scale, chart inverse and graph time yield the
actual buffered two-jet estimates in the counted flux and Dirac cylinder.
There is no separate bound on a derivative, or identity of a new graph. -/
theorem c30rTod6_the_same_actual_uncut_extreme_roof_already_pays_both_buffered_native_height_jets_in_every_admissible_scaled_chart_of_its_own_marked_cylinder
 {Q C:Type*}[TopologicalSpace Q][ChartedSpace W Q][TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (h:ℝ×C→ℝ)(b:ℝ)(hs:ContMDiffOn CI RModel ∞ h (Ioi b×ˢ(univ:Set C)))
 (paid:∀i:C,let a:=chartAt Ω i
    let p:=c30rTod5ExtremeRatioOneSpatialFoot (a i)
    let f:=fun ε (x:W)=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
    ∃R>0,∀σ∈Ioo (0:ℝ) 1,∀j:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈Metric.closedBall p R,
         ‖iteratedFDeriv ℝ j (f ε) x‖≤c*ε^σ)
 (l:OpenPartialHomeomorph Q (ℝ×C))(graphTime:Q→ℝ)
 (gs:ContMDiffOn CutModel RModel ∞ graphTime l.source)
 (read:∀q∈l.source,h (l q)=graphTime q)
 (i:C)(K:Set Ω)(a₀ a₁:ℝ)(Kc:IsCompact K)(kin:K⊆(chartAt Ω i).target)(ap:0<a₀)(ord:a₀<a₁)
 (e:ℝ→OpenPartialHomeomorph Q W)
 (charts:∀n,(e n).source={q|q∈l.source ∧ (l q).2∈(chartAt Ω i).source} ∧
       (e n).target=originalCylinderAxisCL ⁻¹' (Ioo 0 (Real.exp (n-b))×ˢ(chartAt Ω i).target) ∧
       ContMDiffOn CutModel CutModel ∞ (e n) (e n).source ∧ ContMDiffOn CutModel CutModel ∞ (e n).symm (e n).target ∧
       ∀x∈(e n).target,l ((e n).symm x)=(n-Real.log (x 0),(chartAt Ω i).symm (originalCylinderAxisCL x).2)):
 let B:=originalCylinderAxisCL ⁻¹' (Icc a₀ a₁×ˢK)
 let v:=fun n x=>Real.exp (-n)*graphTime ((e n).symm x)
 TendstoUniformlyOn v (fun _=>0) atTop B ∧
 ∃J≥0,∀ᶠ n in atTop,∀x∈B,DifferentiableAt ℝ (v n) x ∧ DifferentiableAt ℝ (fderiv ℝ (v n)) x ∧
   ‖fderiv ℝ (fderiv ℝ (v n)) x‖≤J ∧
     ∀i,let p:=fun y=>normCutSpatialPartial (v n) y i;
     |p x|≤J ∧ ∀j,|normCutSpatialPartial p x j|≤J:=by
 classical
 intro B v
 let a:=chartAt Ω i
 let eps:=fun n:ℝ=>Real.exp (-n)
 let g:=fun ε (x:W)=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
 have bc:IsCompact B:=originalCylinderAxisCL.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod Kc)
 have inB:∀x∈B,0<x 0 ∧ (x 1,x 2)∈a.target:=fun x hx=>⟨ap.trans_le hx.1.1,kin hx.2⟩
 have Tarr:∀ᶠ n:ℝ in atTop,B⊆(e n).target:=by
   filter_upwards [eventually_gt_atTop (b+Real.log a₁)] with n hn x hx
   rw [(charts n).2.1]
   have grow:a₁<Real.exp (n-b):=by
     have cut:Real.log a₁<n-b:=by linarith only [hn]
     simpa only [Real.exp_log (ap.trans ord)] using Real.exp_lt_exp.mpr cut
   exact ⟨⟨ap.trans_le hx.1.1,hx.1.2.trans_lt grow⟩,kin hx.2⟩
 have smooth(n:ℝ)(x:W)(hx:x∈(e n).target):ContDiffAt ℝ ∞ (v n) x:=by
   have yz:=(e n).map_target hx
   rw [(charts n).1] at yz
   have hS:ContMDiffAt CutModel RModel ∞ graphTime ((e n).symm x):=gs.contMDiffAt (l.open_source.mem_nhds yz.1)
   have eS:=((charts n).2.2.2.1).contMDiffAt ((e n).open_target.mem_nhds hx)
   exact contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.mp (hS.comp x eS))
 have same(n:ℝ)(x:W)(hx:x∈(e n).target):v n =ᶠ[𝓝 x] g (eps n):=by
   filter_upwards [(e n).open_target.eventually_mem hx] with y hy
   have ys:=(e n).map_target hy
   rw [(charts n).1] at ys
   have yt:=hy
   rw [(charts n).2.1] at yt
   have yp:0<y 0:=yt.1.1
   have eqA:l ((e n).symm y)=(n-Real.log (y 0),a.symm (y 1,y 2)):=(charts n).2.2.2.2 _ hy
   dsimp only [v,g,eps]
   rw [←read _ ys.1,eqA,Real.log_mul (Real.exp_pos _).ne' yp.ne',Real.log_exp]
   congr 2 <;> ring
 have ep:Tendsto eps atTop (𝓝 0):=Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
 let β:ℝ:=1/2
 have bp:0<β:=by norm_num [β]
 have b1:β<1:=by norm_num [β]
 have zeroPow:Tendsto (fun n=>eps n^β) atTop (𝓝 0):=by
   have hC:ContinuousAt (fun t:ℝ=>t^β) 0:=Real.continuousAt_rpow_const _ _ (Or.inr bp.le)
   simpa only [Function.comp_def,Real.zero_rpow bp.ne'] using hC.tendsto.comp ep
 have bound(j:ℕ):∃c≥0,∀ᶠ n:ℝ in atTop,∀x∈B,‖iteratedFDeriv ℝ j (v n) x‖≤c*(eps n)^β:=by
   obtain ⟨c,cp,δ,dp,all⟩:=c30rTod6_every_prescribed_positive_ratio_and_angular_compact_of_the_same_extreme_roof_has_its_true_all_order_subcritical_estimates
     h b hs paid a (contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)) B bc inB β ⟨bp,b1⟩ j
   refine ⟨c,cp,?_⟩
   filter_upwards [Tarr,ep.eventually (gt_mem_nhds dp)] with n t small x hx
   rw [((same n x (t hx)).iteratedFDeriv ℝ j).eq_of_nhds]
   exact all (eps n) ⟨Real.exp_pos _,small⟩ x hx
 obtain ⟨c₀,c₀p,zero⟩:=bound 0
 obtain ⟨c₁,c₁p,one⟩:=bound 1
 obtain ⟨c₂,c₂p,two⟩:=bound 2
 refine ⟨?_,c₁+c₂,add_nonneg c₁p c₂p,?_⟩
 · rw [Metric.tendstoUniformlyOn_iff]
   intro t tp
   have cv:Tendsto (fun n=>c₀*eps n^β) atTop (𝓝 0):=by simpa only [mul_zero] using zeroPow.const_mul c₀
   filter_upwards [cv.eventually (gt_mem_nhds tp),zero] with n small all x hx
   have z:|v n x|≤c₀*eps n^β:=by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using all x hx
   simpa only [Pi.zero_apply,Real.dist_eq,sub_zero,zero_sub,abs_neg] using z.trans_lt small
 · filter_upwards [Tarr,one,two,zeroPow.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n inside b₁ b₂ small x hx
   have cx:=smooth n x (inside hx)
   have dx:=cx.differentiableAt (by simp)
   have ds: DifferentiableAt ℝ (fderiv ℝ (v n)) x:=(cx.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
   have fst:‖fderiv ℝ (v n) x‖≤c₁:=by
     exact (by simpa only [norm_iteratedFDeriv_one] using (b₁ x hx) : ‖fderiv ℝ (v n) x‖≤c₁*eps n^β).trans
         (mul_le_of_le_one_right c₁p small.le)
   have snd:‖fderiv ℝ (fderiv ℝ (v n)) x‖≤c₂:=by
     have e₁:‖fderiv ℝ (fderiv ℝ (v n)) x‖=‖iteratedFDeriv ℝ 2 (v n) x‖:=by
       rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
     exact e₁.le.trans ((b₂ x hx).trans (mul_le_of_le_one_right c₂p small.le))
   refine ⟨dx,ds,snd.trans (le_add_of_nonneg_left c₁p),?_⟩
   intro u
   have p₁:|normCutSpatialPartial (v n) x u|≤‖fderiv ℝ (v n) x‖:=by
     simpa only [normCutSpatialPartial,Real.norm_eq_abs,horizon_appendix_endUnitAxis_norm,mul_one] using (fderiv ℝ (v n) x).le_opNorm (endUnitAxis u)
   exact ⟨p₁.trans (fst.trans (le_add_of_nonneg_right c₂p)),fun j=>(onePhysicalRoofCutSecondNF _ _ u j ds).trans (snd.trans (le_add_of_nonneg_left c₁p))⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_same_actual_uncut_extreme_roof_already_pays_both_buffered_native_height_jets_in_every_admissible_scaled_chart_of_its_own_marked_cylinder
