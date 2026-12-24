import C30RTod6TheActualMaximalFillingsWithTheirOwnMeasuredTimeAnglesAndOriginalZeroGaugeSelectOneSmoothPuncturedEndWithoutExternalAnalyticReceipts
import C30RTod6TheThreeActualNormalizedRoofSlopesOfTheRecedingMaximalFillingsSupplyTheWholeRegularRimExtractionInTheOriginalCorotatingMeridianAtTheSameMovingEvents

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem tod6_local_Ctwo_material_inverse
 (X W:P→ℝ)(p:P)(xs:ContDiffAt ℝ 2 X p)(ws:ContDiffAt ℝ 2 W p)
 (non:fderiv ℝ X p (1,0)≠0):
 let R:=fun a:P=>(X a,a.2)
 ∃v:P→ℝ,ContDiffAt ℝ 2 v (R p) ∧ (v∘R)=ᶠ[𝓝 p] W:=by
 intro R
 let F:P×ℝ→ℝ:=fun a=>X (a.2,a.1.2)-a.1.1
 let point: P×ℝ:=(R p,p.1)
 let leg:P×ℝ→P:=fun a=>(a.2,a.1.2)
 have legS:ContDiff ℝ 2 leg:=contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
 have FS:ContDiffAt ℝ 2 F point:=
   (xs.comp point legS.contDiffAt).sub (contDiff_fst.comp contDiff_fst).contDiffAt
 let c:=fderiv ℝ F point (0,1)
 have nonC:c≠0:=by
   have I:HasDerivAt (fun b:ℝ=>(R p,b)) (0,1) p.1:=(hasDerivAt_const p.1 (R p)).prodMk (hasDerivAt_id p.1)
   have K:HasDerivAt (fun b:ℝ=>(b,p.2)) (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
   have d:HasDerivAt (fun b:ℝ=>X (b,p.2)-X p) (fderiv ℝ X p (1,0)) p.1:=
     (((xs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 K).sub_const _)
   have d':HasDerivAt (fun b:ℝ=>X (b,p.2)-X p) c p.1:=
     (FS.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 I
   rwa [d'.unique d]
 let L:ℝ→L[ℝ]ℝ:=c • ContinuousLinearMap.id ℝ ℝ
 let J:ℝ→L[ℝ]ℝ:=c⁻¹ • ContinuousLinearMap.id ℝ ℝ
 let A:ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.equivOfInverse L J
   (fun x=>by change c⁻¹*(c*x)=x;field_simp)
   (fun x=>by change c*(c⁻¹*x)=x;field_simp)
 have eq:(fderiv ℝ F point).comp (ContinuousLinearMap.inr ℝ P ℝ)=L:=by
   apply ContinuousLinearMap.ext; intro a
   change fderiv ℝ F point (0,a)=c*a
   rw [show ((0,a):P×ℝ)=a • ((0,1):P×ℝ) by simp,map_smul,smul_eq_mul]
   exact mul_comm _ _
 have inv:((fderiv ℝ F point).comp (ContinuousLinearMap.inr ℝ P ℝ)).IsInvertible:=by
   rw [eq];exact ⟨A,rfl⟩
 let g:=FS.implicitFunction (by decide) inv
 have gs:ContDiffAt ℝ 2 g (R p):=FS.contDiffAt_implicitFunction _ _
 have read:∀ᶠ z in 𝓝 point,F z=F point ↔ g z.1=z.2:=FS.eventually_apply_eq_iff_implicitFunction _ _
 have center:g (R p)=p.1:=read.self_of_nhds.mp rfl
 have rs:ContDiffAt ℝ 2 R p:=xs.prodMk contDiffAt_snd
 let v:=fun a:P=>W (g a,a.2)
 have pg:(g (R p),(R p).2)=p:=by rw [center]
 have vS:ContDiffAt ℝ 2 v (R p):=by
   have wS:ContDiffAt ℝ 2 W (g (R p),(R p).2):=pg.symm ▸ ws
   exact wS.comp (R p) (gs.prodMk contDiffAt_snd)
 have path:ContinuousAt (fun a:P=>(R a,a.1)) p:=rs.continuousAt.prodMk continuousAt_fst
 refine ⟨v,vS,?_⟩
 filter_upwards [path.tendsto.eventually read] with q h
 have gp:g (R q)=q.1:=h.mp (by change X q-X q=X p-X p;simp)
 change W (g (R q),q.2)=W q
 rw [gp]

private theorem tod6_Ctwo_filled_graph_writes_itself_at_a_regular_comparison_point
 (t:P→ℝ)(p:P)(ts:ContDiffAt ℝ 2 t p)
 (non:0<Real.cosh (t p)+p.1*Real.sinh (t p)*(fderiv ℝ t p (1,0))):
 ∃v:P→ℝ,ContDiffAt ℝ 2 v (c30rTod6MovingTrueRindlerSpace t p) ∧
   (v∘c30rTod6MovingTrueRindlerSpace t)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t:=by
 let X:=fun a:P=>a.1*Real.cosh (t a)
 have sp:ContDiffAt ℝ 2 (fun a=>Real.exp (t a)) p:=Real.contDiff_exp.contDiffAt.comp p ts
 have sn:ContDiffAt ℝ 2 (fun a=>Real.exp (-(t a))) p:=Real.contDiff_exp.contDiffAt.comp p ts.neg
 have xs:ContDiffAt ℝ 2 X p:=by simpa only [X,Real.cosh_eq] using contDiffAt_fst.mul ((sp.add sn).div_const 2)
 have ws:ContDiffAt ℝ 2 (c30rTod6MovingTrueRindlerTime t) p:=by
   change ContDiffAt ℝ 2 (fun a:P=>a.1*Real.sinh (t a)) p
   simpa only [Real.sinh_eq] using contDiffAt_fst.mul ((sp.sub sn).div_const 2)
 have dt:DifferentiableAt ℝ t p:=ts.differentiableAt (by simp)
 let fr:P→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ Ω
 have xc:=fr.hasFDerivAt.mul ((Real.hasDerivAt_cosh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have dx:fderiv ℝ X p (1,0)=Real.cosh (t p)+p.1*Real.sinh (t p)*(fderiv ℝ t p (1,0)):=by
   change fderiv ℝ (⇑fr*(Real.cosh ∘ t)) p (1,0)=_
   rw [xc.fderiv]
   simp [fr,smul_smul] <;> ring
 exact tod6_local_Ctwo_material_inverse X (c30rTod6MovingTrueRindlerTime t) p xs ws
   (by rw [dx];exact non.ne')


private theorem tod6_cap_read_normalized_meridian_recovers_the_measured_point (ε:ℝ)(ep:0<ε)(y:Ω)(q:V):
 c30rTod6TrueNormalizedPositiveMeridianLinear ε ((ε*q 0,(y.1+ε*q 1,y.2+ε*q 2))-(0,y))=q:=by
 apply PiLp.ext;intro i;fin_cases i <;>
   simp [c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',
     mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

private theorem tod6_cap_read_annular_clock_derivative_in_original_radius_and_angle
 (κ ε:ℝ)(y:Ω)(h:V→ℝ)(p:P)(e:P):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let C:=fun a:P=>L (a-(0,y))
 DifferentiableAt ℝ h (C p)→
 DifferentiableAt ℝ (fun a:P=>κ*h (C a)) p ∧
 fderiv ℝ (fun a:P=>κ*h (C a)) p e=κ*fderiv ℝ h (C p) (L e):=by
 intro L C hs
 have DC:HasFDerivAt C L p:=by
   have pre:HasFDerivAt (fun a:P=>a-(0,y)) (ContinuousLinearMap.id ℝ P) p:=(hasFDerivAt_id p).sub_const _
   have base:HasFDerivAt C (L.comp (ContinuousLinearMap.id ℝ P)) p:=L.hasFDerivAt.comp p pre
   simpa only [ContinuousLinearMap.comp_id] using base
 have D:HasFDerivAt (fun a:P=>κ*h (C a)) (κ • ((fderiv ℝ h (C p)).comp L)) p:=
   (hs.hasFDerivAt.comp p DC).const_smul κ
 exact ⟨D.differentiableAt,by rw [D.fderiv];rfl⟩

private theorem tod6_cap_read_normalized_physical_slope_is_the_actual_axis_derivative
 (h:V→ℝ)(q:V)(i:Ix3):
 actualGraphVerticalPhysicalSlope h (actualAxisRepack.symm (h q,q)) i=fderiv ℝ h q (endUnitAxis i):=by
 change (actualGraphFullJetDisplay h (actualAxisRepack (actualAxisRepack.symm (h q,q))).2).2.2 i=_
 rw [ContinuousLinearEquiv.apply_symm_apply]
 exact actualGraph_same_regraph_actual_slope_in_Appendix_axis h q i

private theorem tod6_cap_read_meridian_radial_jacobian_in_the_original_radius
 (t:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p):
 deriv (fun a:ℝ=>a*Real.cosh (t (a,p.2))) p.1=
  Real.cosh (t p)+p.1*Real.sinh (t p)*fderiv ℝ t p (1,0):=by
 have cd:HasDerivAt (fun a:ℝ=>(a,p.2)) (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
 have dh:HasDerivAt (fun a:ℝ=>t (a,p.2)) (fderiv ℝ t p (1,0)) p.1:=dt.hasFDerivAt.comp_hasDerivAt p.1 cd
 have calcD:=((hasDerivAt_id p.1).mul ((Real.hasDerivAt_cosh (t p)).comp p.1 dh)).deriv
 exact calcD.trans (by change 1*Real.cosh (t p)+p.1*(Real.sinh (t p)*fderiv ℝ t p (1,0))=_;ring)


-- In this interface the approximants have exactly the two derivatives actually
-- known on their unaltered domains; smoothness up to the artificial rim is
-- not required, nor is a comparison observer or a single chosen regraph.
private theorem tod6_the_measured_actual_meridians_construct_their_Ctwo_germs_at_the_moving_points
 (κ ε:ℝ)(ep:0<ε)(y:Ω)(h:ℕ→V→ℝ)(h₀:V→ℝ)(q:ℕ→V)(q₀:V)(w₀:P→ℝ):
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 let t:=fun n (p:P)=>κ*h n (C p)
 let t₀:=fun p:P=>κ*h₀ (C p)
 let R:=fun n=>c30rTod6MovingTrueRindlerSpace (t n) (J (q n))
 let r:=c30rTod6MovingTrueRindlerSpace t₀ (J q₀)
 Tendsto (fun n=>actualAxisRepack.symm (h n (q n),q n)) atTop (𝓝 (actualAxisRepack.symm (h₀ q₀,q₀)))→
 (∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (h n) (actualAxisRepack.symm (h n (q n),q n)) i) atTop
             (𝓝 (actualGraphVerticalPhysicalSlope h₀ (actualAxisRepack.symm (h₀ q₀,q₀)) i)))→
 (∀ᶠ n in atTop,ContDiffAt ℝ 2 (h n) (q n))→DifferentiableAt ℝ h₀ q₀→
 DifferentiableAt ℝ w₀ r→((w₀∘c30rTod6MovingTrueRindlerSpace t₀)=ᶠ[𝓝 (J q₀)]c30rTod6MovingTrueRindlerTime t₀)→
 0<deriv (fun a:ℝ=>a*Real.cosh (t₀ (a,(J q₀).2))) (J q₀).1→
 ∃v:ℕ→P→ℝ,
 (∀ᶠ j in atTop,ContDiffAt ℝ 2 (v j) (R j) ∧
 ((v j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (J (q j))]c30rTod6MovingTrueRindlerTime (t j)) ∧
 Tendsto R atTop (𝓝 r) ∧ Tendsto (fun j=>v j (R j)) atTop (𝓝 (w₀ r)) ∧
 ∀e:P,Tendsto (fun j=>fderiv ℝ (v j) (R j) e) atTop (𝓝 (fderiv ℝ w₀ r e)):=by
 intro C J t t₀ R r ev sl reg0 d₀ dv same pose
 classical
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 have inverse(a:V):C (J a)=a:=tod6_cap_read_normalized_meridian_recovers_the_measured_point ε ep y a
 have Cs:ContDiff ℝ 2 C:=L.contDiff.comp (contDiff_id.sub contDiff_const)
 have tS:∀ᶠ j in atTop,ContDiffAt ℝ 2 (t j) (J (q j)):=by
   filter_upwards [reg0] with j hj
   have ds:ContDiffAt ℝ 2 (h j) (C (J (q j))):=by rw [inverse];exact hj
   exact contDiffAt_const.mul (ds.comp _ Cs.contDiffAt)
 have tD:DifferentiableAt ℝ t₀ (J q₀):=by
   have ds:DifferentiableAt ℝ h₀ (C (J q₀)):=by rw [inverse];exact d₀
   exact (tod6_cap_read_annular_clock_derivative_in_original_radius_and_angle κ ε y h₀ (J q₀) (1,0) ds).1
 have jr(a:V):L (1,0)=ε⁻¹•endUnitAxis 0:=by
   simp [L,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply]
 have radial(f:V→ℝ)(a:V)(d:DifferentiableAt ℝ f a):
     fderiv ℝ (fun p:P=>κ*f (C p)) (J a) (1,0)=κ*(ε⁻¹*fderiv ℝ f a (endUnitAxis 0)):=by
   have dC:DifferentiableAt ℝ f (C (J a)):=by rw [inverse];exact d
   have u:fderiv ℝ (fun p:P=>κ*f (C p)) (J a) (1,0)=κ*fderiv ℝ f (C (J a)) (L (1,0)):=
      (tod6_cap_read_annular_clock_derivative_in_original_radius_and_angle κ ε y f (J a) (1,0) dC).2
   rw [u,inverse,jr a,map_smul,smul_eq_mul]
 have diffPrice:Tendsto (fun n=>fderiv ℝ (t n) (J (q n)) (1,0)) atTop (𝓝 (fderiv ℝ t₀ (J q₀) (1,0))):=by
   have col:Tendsto (fun j=>fderiv ℝ (h j) (q j) (endUnitAxis 0)) atTop (𝓝 (fderiv ℝ h₀ q₀ (endUnitAxis 0))):=by
      simpa only [tod6_cap_read_normalized_physical_slope_is_the_actual_axis_derivative] using sl 0
   rw [radial h₀ q₀ d₀]
   apply ((tendsto_const_nhds (x:=κ)).mul ((tendsto_const_nhds (x:=ε⁻¹)).mul col)).congr'
   filter_upwards [reg0] with j hj
   exact (radial (h j) _ (hj.differentiableAt (by norm_num))).symm
 have data:Tendsto (fun n=>(h n (q n),q n)) atTop (𝓝 (h₀ q₀,q₀)):=by
   have u:=actualAxisRepack.continuous.continuousAt.tendsto.comp ev
   have eq:(⇑actualAxisRepack ∘ (fun n=>actualAxisRepack.symm (h n (q n),q n)))=(fun n=>(h n (q n),q n)):=funext (fun n=>actualAxisRepack.apply_symm_apply _)
   rw [eq,ContinuousLinearEquiv.apply_symm_apply] at u;exact u
 have tv:Tendsto (fun j=>t j (J (q j))) atTop (𝓝 (t₀ (J q₀))):=by
   have ht:Tendsto (fun n=>h n (q n)) atTop (𝓝 (h₀ q₀)):=continuous_fst.continuousAt.tendsto.comp data
   simpa only [t,t₀,inverse] using (tendsto_const_nhds (x:=κ)).mul ht
 have qc:Tendsto q atTop (𝓝 q₀):=continuous_snd.continuousAt.tendsto.comp data
 have c0:Continuous (fun a:V=>a 0):=PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0
 have rc:Tendsto (fun j=>(J (q j)).1) atTop (𝓝 (J q₀).1):=(tendsto_const_nhds (x:=ε)).mul (c0.continuousAt.tendsto.comp qc)
 let A:=fun (f:P→ℝ) (p:P)=>Real.cosh (f p)+p.1*Real.sinh (f p)*(fderiv ℝ f p (1,0))
 have ac:Tendsto (fun j=>A (t j) (J (q j))) atTop (𝓝 (A t₀ (J q₀))):=
   (Real.continuous_cosh.continuousAt.tendsto.comp tv).add ((rc.mul (Real.continuous_sinh.continuousAt.tendsto.comp tv)).mul diffPrice)
 have pos:0<A t₀ (J q₀):=by
   rw [tod6_cap_read_meridian_radial_jacobian_in_the_original_radius t₀ (J q₀) tD] at pose
   exact pose
 let el:=fun j (b:P→ℝ)=>ContDiffAt ℝ 2 b (R j) ∧
   (b∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (J (q j))]c30rTod6MovingTrueRindlerTime (t j)
 have got:∀ᶠ j in atTop,∃b,el j b:=by
   filter_upwards [tS,ac.eventually (Ioi_mem_nhds pos)] with j c p
   exact tod6_Ctwo_filled_graph_writes_itself_at_a_regular_comparison_point (t j) (J (q j)) c p
 let b:=fun j=>if h:∃v,el j v then Classical.choose h else (fun _:P=>0)
 have ready:∀ᶠ j in atTop,el j (b j):=got.mono (fun j hj=>by
   dsimp only [b];rw [dif_pos hj];exact Classical.choose_spec hj)
 refine ⟨b,ready,?_⟩
 apply c30rTod6_the_actual_normalized_graph_events_and_three_original_slopes_pay_the_full_regular_first_jet_convergence_on_the_same_moving_positive_material_cut
  κ ε ep y h h₀ q q₀ b w₀ ev sl _ d₀ dv same pose
 filter_upwards [reg0,ready] with j hj rj
 exact ⟨hj.differentiableAt (by norm_num),rj.1.differentiableAt (by norm_num),rj.2⟩

/-- The original geometric measurements on the eventual, unaltered filling
annuli now give the actual physical moving *regular* chart germs at the
cut, as well as their first jets. Choose the parameter and the punctured
solution only once. No smoothness of an approximant at the missing axis,
no preselected regraph of a filling, and no regular-chart convergence are
inputs. The remaining local data are exactly the limiting meridian and its
positive radial Jacobian (already produced by spacelikeness on the punctured
collar). -/
theorem c30rTod6_the_actual_receding_geometrically_maximal_fillings_supply_their_own_regular_observation_germs_and_all_first_jets_on_every_moving_true_positive_comparison_sphere
 (G:ℝ→Cov2)(δ:ℝ)(s:ℕ→ℝ)(sp:∀n,s n∈Icc δ 1)(u:ℕ→V→ℝ)
 (a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u)
 (D:Opens V)(cover:(⋃k:ℕ,ball (a k).z (a k).R)=D):
 ∃(d:ℕ→ℕ)(s₀:ℝ)(h:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ h D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay h y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ h y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
 ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun j=>x (b j)) atTop (𝓝 p) ∧
 ∀(κ ε:ℝ),0<ε→∀(y:Ω)(v₀:P→ℝ),
 let C:=fun z:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (z-(0,y))
 let J:=fun z:V=>(ε*z 0,(y.1+ε*z 1,y.2+ε*z 2))
 let t:=fun j (z:P)=>κ*u (d (b j)) (C z)
 let t₀:=fun z:P=>κ*h (C z)
 let R:=fun j=>c30rTod6MovingTrueRindlerSpace (t j) (J (x (b j)))
 let r:=c30rTod6MovingTrueRindlerSpace t₀ (J p)
 DifferentiableAt ℝ v₀ r→((v₀∘c30rTod6MovingTrueRindlerSpace t₀)=ᶠ[𝓝 (J p)]c30rTod6MovingTrueRindlerTime t₀)→
 0<deriv (fun l:ℝ=>l*Real.cosh (t₀ (l,(J p).2))) (J p).1→
 ∃v:ℕ→P→ℝ,(∀ᶠ j in atTop,ContDiffAt ℝ 2 (v j) (R j) ∧
  ((v j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (J (x (b j)))]c30rTod6MovingTrueRindlerTime (t j)) ∧
 Tendsto R atTop (𝓝 r) ∧ Tendsto (fun j=>v j (R j)) atTop (𝓝 (v₀ r)) ∧
 ∀e:P,Tendsto (fun j=>fderiv ℝ (v j) (R j) e) atTop (𝓝 (fderiv ℝ v₀ r e)):=by
 obtain ⟨d,s₀,h,dm,sp0,sc,hs,hjet,eq,move⟩:=
   c30rTod6_the_original_receding_finite_maximal_fillings_and_their_true_time_angles_alone_determine_the_smooth_punctured_comparison_at_one_parameter_on_all_moving_cuts G δ s sp u a D cover
 refine ⟨d,s₀,h,dm,sp0,sc,hs,hjet,eq,?_⟩
 intro K kc kd x all
 obtain ⟨b,p,bm,pk,xc,events,slopes⟩:=move K kc kd x all
 have pd:p∈D:=kd pk
 have pi:p∈⋃k:ℕ,ball (a k).z (a k).R:=cover.symm ▸ pd
 obtain ⟨k,hin⟩:=mem_iUnion.mp pi
 have incl:ball (a k).z (a k).R⊆ball (a k).z (2*(a k).R):=ball_subset_ball (by linarith only [(a k).rp])
 have tN:Tendsto (fun j=>d (b j)) atTop atTop:=dm.tendsto_atTop.comp bm.tendsto_atTop
 have rg:∀ᶠ j in atTop,ContDiffAt ℝ 2 (u (d (b j))) (x (b j)):=by
   filter_upwards [tN.eventually_ge_atTop (a k).first, xc.eventually (isOpen_ball.mem_nhds (incl hin))] with j hj ij
   exact ((a k).regular _ hj).contDiffAt (isOpen_ball.mem_nhds ij)
 refine ⟨b,p,bm,pk,xc,?_⟩
 intro κ ε ep y v₀ C J t t₀ R r diff same pos
 exact tod6_the_measured_actual_meridians_construct_their_Ctwo_germs_at_the_moving_points κ ε ep y
   (fun j=>u (d (b j))) h (fun j=>x (b j)) p v₀ events slopes rg ((hs.contDiffAt (D.isOpen.mem_nhds pd)).differentiableAt (by simp)) diff same pos

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_receding_geometrically_maximal_fillings_supply_their_own_regular_observation_germs_and_all_first_jets_on_every_moving_true_positive_comparison_sphere
