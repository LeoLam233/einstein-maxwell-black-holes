import C30RTod6OneMovingPhysicalCutOfTheOriginalPositiveFillingsPaysAllRegularFirstJetsByItsTrueSpacelikeRadialJacobianInsteadOfAnotherCompactnessExtraction

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)

/-- The actual affine transformation to the normalized annular physical
three-space. Its linear part is all that acts on the moving first jets. -/
def c30rTod6TrueNormalizedPositiveMeridianLinear (ε:ℝ):P→L[ℝ]V:=
 (ContinuousLinearMap.fst ℝ ℝ Ω).smulRight (ε⁻¹ • endUnitAxis 0)+
 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (ε⁻¹ • endUnitAxis 1)+
 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (ε⁻¹ • endUnitAxis 2)

private theorem tod6_true_normalized_meridian_recovers_the_measured_point (ε:ℝ)(ep:0<ε)(y:Ω)(q:V):
 c30rTod6TrueNormalizedPositiveMeridianLinear ε ((ε*q 0,(y.1+ε*q 1,y.2+ε*q 2))-(0,y))=q:=by
 apply PiLp.ext;intro i;fin_cases i <;>
   simp [c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',
     mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

private theorem tod6_true_annular_clock_derivative_in_original_radius_and_angle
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

private theorem tod6_true_normalized_physical_slope_is_the_actual_axis_derivative
 (h:V→ℝ)(q:V)(i:Ix3):
 actualGraphVerticalPhysicalSlope h (actualAxisRepack.symm (h q,q)) i=fderiv ℝ h q (endUnitAxis i):=by
 change (actualGraphFullJetDisplay h (actualAxisRepack (actualAxisRepack.symm (h q,q))).2).2.2 i=_
 rw [ContinuousLinearEquiv.apply_symm_apply]
 exact actualGraph_same_regraph_actual_slope_in_Appendix_axis h q i

private theorem tod6_true_meridian_radial_jacobian_in_the_original_radius
 (t:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p):
 deriv (fun a:ℝ=>a*Real.cosh (t (a,p.2))) p.1=
  Real.cosh (t p)+p.1*Real.sinh (t p)*fderiv ℝ t p (1,0):=by
 have cd:HasDerivAt (fun a:ℝ=>(a,p.2)) (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
 have dh:HasDerivAt (fun a:ℝ=>t (a,p.2)) (fderiv ℝ t p (1,0)) p.1:=dt.hasFDerivAt.comp_hasDerivAt p.1 cd
 have calcD:=((hasDerivAt_id p.1).mul ((Real.hasDerivAt_cosh (t p)).comp p.1 dh)).deriv
 exact calcD.trans (by change 1*Real.cosh (t p)+p.1*(Real.sinh (t p)*fderiv ℝ t p (1,0))=_;ring)

/-- Use the exact three measured columns and event returned by the actual
punctured maximal-graph extraction. Neither a second extraction in regular
coordinates nor regularly written slopes as convergence inputs are needed. -/
theorem c30rTod6_the_actual_normalized_graph_events_and_three_original_slopes_pay_the_full_regular_first_jet_convergence_on_the_same_moving_positive_material_cut
 (κ ε:ℝ)(ep:0<ε)(y:Ω)(h:ℕ→V→ℝ)(h₀:V→ℝ)(q:ℕ→V)(q₀:V)(w:ℕ→P→ℝ)(w₀:P→ℝ):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let C:=fun p:P=>L (p-(0,y))
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 let t:=fun n (p:P)=>κ*h n (C p)
 let t₀:=fun p:P=>κ*h₀ (C p)
 let R:=fun n=>c30rTod6MovingTrueRindlerSpace (t n) (J (q n))
 let r:=c30rTod6MovingTrueRindlerSpace t₀ (J q₀)
 Tendsto (fun n=>actualAxisRepack.symm (h n (q n),q n)) atTop (𝓝 (actualAxisRepack.symm (h₀ q₀,q₀)))→
 (∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (h n) (actualAxisRepack.symm (h n (q n),q n)) i) atTop
      (𝓝 (actualGraphVerticalPhysicalSlope h₀ (actualAxisRepack.symm (h₀ q₀,q₀)) i)))→
 (∀ᶠ n in atTop,DifferentiableAt ℝ (h n) (q n) ∧ DifferentiableAt ℝ (w n) (R n) ∧
    ((w n)∘c30rTod6MovingTrueRindlerSpace (t n))=ᶠ[𝓝 (J (q n))]c30rTod6MovingTrueRindlerTime (t n))→
 DifferentiableAt ℝ h₀ q₀→DifferentiableAt ℝ w₀ r→
 ((w₀∘c30rTod6MovingTrueRindlerSpace t₀)=ᶠ[𝓝 (J q₀)]c30rTod6MovingTrueRindlerTime t₀)→
 0<deriv (fun a:ℝ=>a*Real.cosh (t₀ (a,(J q₀).2))) (J q₀).1→
 Tendsto R atTop (𝓝 r) ∧ Tendsto (fun n=>w n (R n)) atTop (𝓝 (w₀ r)) ∧
 ∀e:P,Tendsto (fun n=>fderiv ℝ (w n) (R n) e) atTop (𝓝 (fderiv ℝ w₀ r e)):=by
 intro L C J t t₀ R r events slopes good diff dv same pos
 have inverse(a:V):C (J a)=a:=tod6_true_normalized_meridian_recovers_the_measured_point ε ep y a
 have both:Tendsto (fun n=>(h n (q n),q n)) atTop (𝓝 (h₀ q₀,q₀)):=by
   have e:=actualAxisRepack.continuous.continuousAt.tendsto.comp events
   have u:(⇑actualAxisRepack ∘ (fun n=>actualAxisRepack.symm (h n (q n),q n)))=(fun n=>(h n (q n),q n)):=funext (fun n=>actualAxisRepack.apply_symm_apply _)
   rw [u,ContinuousLinearEquiv.apply_symm_apply] at e
   exact e
 have qc:Tendsto q atTop (𝓝 q₀):=continuous_snd.continuousAt.tendsto.comp both
 have hc:Tendsto (fun n=>h n (q n)) atTop (𝓝 (h₀ q₀)):=continuous_fst.continuousAt.tendsto.comp both
 have js:Continuous J:=by
   have Q:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader.continuous
   exact (continuous_const.mul (continuous_fst.comp Q)).prodMk
    ((continuous_const.add (continuous_const.mul (continuous_fst.comp (continuous_snd.comp Q)))).prodMk
     (continuous_const.add (continuous_const.mul (continuous_snd.comp (continuous_snd.comp Q)))))
 have tc:Tendsto (fun n=>t n (J (q n))) atTop (𝓝 (t₀ (J q₀))):=by
   simpa only [t,t₀,inverse] using (tendsto_const_nhds (x:=κ)).mul hc
 have col(i:Ix3):Tendsto (fun n=>fderiv ℝ (h n) (q n) (endUnitAxis i)) atTop (𝓝 (fderiv ℝ h₀ q₀ (endUnitAxis i))):=by
   simpa only [tod6_true_normalized_physical_slope_is_the_actual_axis_derivative] using slopes i
 have span(f:V→ℝ)(a b:V):fderiv ℝ f a b=∑i:Ix3,b i*fderiv ℝ f a (endUnitAxis i):=by
   calc _=fderiv ℝ f a (∑i:Ix3,b i • endUnitAxis i):=congrArg (fderiv ℝ f a) (sum_smul_endUnitAxis b).symm
        _=_:=by simp only [map_sum,map_smul,smul_eq_mul]
 have diffC:DifferentiableAt ℝ h₀ (C (J q₀)):=by rw [inverse];exact diff
 have diffN(n:ℕ)(hn:DifferentiableAt ℝ (h n) (q n)):DifferentiableAt ℝ (h n) (C (J (q n))):=by rw [inverse];exact hn
 have dc(e:P):Tendsto (fun n=>fderiv ℝ (t n) (J (q n)) e) atTop (𝓝 (fderiv ℝ t₀ (J q₀) e)):=by
   have at₀:=tod6_true_annular_clock_derivative_in_original_radius_and_angle κ ε y h₀ (J q₀) e diffC
   have sums:=tendsto_finsetSum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset Ix3))=>(tendsto_const_nhds (x:=(L e) i)).mul (col i))
   have full:Tendsto (fun n=>κ*fderiv ℝ (h n) (q n) (L e)) atTop (𝓝 (κ*fderiv ℝ h₀ q₀ (L e))):=by
     have eN:(fun n=>fderiv ℝ (h n) (q n) (L e))=(fun n=>∑i:Ix3,(L e) i*fderiv ℝ (h n) (q n) (endUnitAxis i)):=funext (fun n=>span (h n) (q n) (L e))
     have ff:Tendsto (fun n=>fderiv ℝ (h n) (q n) (L e)) atTop (𝓝 (fderiv ℝ h₀ q₀ (L e))):=by rw [eN,span h₀ q₀ (L e)];exact sums
     exact (tendsto_const_nhds (x:=κ)).mul ff
   have at0:fderiv ℝ t₀ (J q₀) e=κ*fderiv ℝ h₀ (C (J q₀)) (L e):=at₀.2
   rw [inverse] at at0
   rw [at0]
   apply full.congr'
   filter_upwards [good] with n g
   have h₁:=tod6_true_annular_clock_derivative_in_original_radius_and_angle κ ε y (h n) (J (q n)) e (diffN n g.1)
   have atn:fderiv ℝ (t n) (J (q n)) e=κ*fderiv ℝ (h n) (C (J (q n))) (L e):=h₁.2
   rw [inverse] at atn
   exact atn.symm
 have d₀:DifferentiableAt ℝ t₀ (J q₀):=(tod6_true_annular_clock_derivative_in_original_radius_and_angle κ ε y h₀ (J q₀) (1,0) diffC).1
 have actual:∀ᶠ n in atTop,DifferentiableAt ℝ (t n) (J (q n)) ∧ DifferentiableAt ℝ (w n) (R n) ∧
    ((w n)∘c30rTod6MovingTrueRindlerSpace (t n))=ᶠ[𝓝 (J (q n))]c30rTod6MovingTrueRindlerTime (t n):=by
   filter_upwards [good] with n g
   exact ⟨(tod6_true_annular_clock_derivative_in_original_radius_and_angle κ ε y (h n) (J (q n)) (1,0) (diffN n g.1)).1,g.2⟩
 have pn:=tod6_true_meridian_radial_jacobian_in_the_original_radius t₀ (J q₀) d₀
 exact c30rTod6_the_original_moving_positive_spacelike_meridians_give_their_true_regular_events_and_all_first_slopes_at_the_same_cut_without_independent_regularity_of_the_regraphs
   t w t₀ w₀ (fun n=>J (q n)) (J q₀) (js.continuousAt.tendsto.comp qc) tc dc (pn ▸ pos) actual d₀ dv same

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_normalized_graph_events_and_three_original_slopes_pay_the_full_regular_first_jet_convergence_on_the_same_moving_positive_material_cut
