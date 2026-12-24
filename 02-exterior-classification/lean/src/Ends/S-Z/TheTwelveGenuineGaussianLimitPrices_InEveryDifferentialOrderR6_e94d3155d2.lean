import C30RSeatEndsTheActualMetricAndFaradayPullbacksOnOneGenuineFixedAnnulusKeepTheirFullLinearJetErrorThroughAnArbitrarilyChangingBoundedRepresentativeOfTheTrueMaterialPhaseR2
import C30RSeatEndsTheActualGaussianMetricHessianAndChargedFaradayGradientOfTheTrueNearHorizonDilationAreTheNativeJetsOfItsOneOriginalLimitingPhysicalTensorPairR2
open Set Filter Function Topology Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge Tod4 Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
/-- The reference is the actual native function being approximated:
derivatives are four-dimensional words in the physical material variables. -/
structure GenuineCompactMaterialJetLimit (U K:Set E)(g:ℝ→E→ℝ)(f:E→ℝ) : Prop where
  smooth : ∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (g ε) U
  limit : ContDiffOn ℝ ∞ f U
  rate : ActualNHLinearNativeWordError K (fun ε z=>g ε z-f z)

theorem the_actual_Gaussian_native_word_is_linear_on_its_true_open_material_room
 (U:Set E)(uo:IsOpen U)(I:List Ix4)(a b:ℝ)(f g:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(gs:ContDiffOn ℝ ∞ g U):
 EqOn (gncActualOrdinaryWord I (fun z=>a*f z+b*g z))
 (fun z=>a*gncActualOrdinaryWord I f z+b*gncActualOrdinaryWord I g z) U:=by
 induction I with
 | nil => intro z _;rfl
 | cons i I ih =>
   intro z Z
   let p:=gncActualOrdinaryWord I f
   let q:=gncActualOrdinaryWord I g
   have dp:DifferentiableAt ℝ p z:=((actualNH_native_word_is_smooth_on_the_same_open_room U uo f fs I).contDiffAt (uo.mem_nhds Z)).differentiableAt (by simp)
   have dq:DifferentiableAt ℝ q z:=((actualNH_native_word_is_smooth_on_the_same_open_room U uo g gs I).contDiffAt (uo.mem_nhds Z)).differentiableAt (by simp)
   have same:gncActualOrdinaryWord I (fun z=>a*f z+b*g z)=ᶠ[𝓝 z](fun z=>a*p z+b*q z):=
     (uo.eventually_mem Z).mono (fun x h=>ih h)
   change fderiv ℝ _ z (eAxis i)=a*fderiv ℝ p z (eAxis i)+b*fderiv ℝ q z (eAxis i)
   have H : HasFDerivAt (fun z=>a*p z+b*q z) (a • fderiv ℝ p z+b • fderiv ℝ q z) z := (dp.hasFDerivAt.const_mul a).add (dq.hasFDerivAt.const_mul b)
   rw [same.fderiv_eq,H.fderiv]
   rfl

private theorem sameNativeSub (U:Set E)(uo:IsOpen U)(I:List Ix4)(f g:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(gs:ContDiffOn ℝ ∞ g U)(x:E)(hx:x∈U):
 gncActualOrdinaryWord I (fun z=>f z-g z) x=gncActualOrdinaryWord I f x-gncActualOrdinaryWord I g x:=by
 simpa only [one_mul,neg_one_mul,←sub_eq_add_neg] using
   the_actual_Gaussian_native_word_is_linear_on_its_true_open_material_room U uo I 1 (-1) f g fs gs hx

private theorem sameNativeScale (U:Set E)(uo:IsOpen U)(I:List Ix4)(b:ℝ)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(x:E)(hx:x∈U):
 gncActualOrdinaryWord I (fun z=>b*f z) x=b*gncActualOrdinaryWord I f x:=by
 simpa only [zero_mul,add_zero] using
   the_actual_Gaussian_native_word_is_linear_on_its_true_open_material_room U uo I b 0 f f fs fs hx

private theorem fixedMaterialWordBound {U K:Set E}(uo:IsOpen U)(kc:IsCompact K)(sub:K⊆U)
 (f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U):
 ActualNHPricedNativeWordError K (fun _=>1) (fun _=>f):=by
 intro I
 obtain ⟨B,h⟩:=kc.exists_bound_of_continuousOn ((actualNH_native_word_is_smooth_on_the_same_open_room U uo f fs I).continuousOn.mono sub)
 exact ⟨max B 0,le_max_right _ _,fun ε ep z Z=>by simpa only [mul_one,←Real.norm_eq_abs] using (h z Z).trans (le_max_left B 0)⟩

theorem genuineCompactMaterialJetLimit_of_its_original_normalized_word_price {U K:Set E}(uo:IsOpen U)(sub:K⊆U)
 (g:ℝ→E→ℝ)(f:E→ℝ)(gs:∀ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (g ε) U)(fs:ContDiffOn ℝ ∞ f U)
 (r:∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀z∈K,|gncActualOrdinaryWord I (g ε) z-gncActualOrdinaryWord I f z|≤B*ε):
 GenuineCompactMaterialJetLimit U K g f:=by
 refine ⟨gs,fs,?_⟩
 intro I
 obtain ⟨B,b,h⟩:=r I
 refine ⟨B,b,fun ε ep z Z=>?_⟩
 rw [sameNativeSub U uo I (g ε) f (gs ε ep) fs z (sub Z)]
 exact h ε ep z Z

private theorem fixedMaterialLimit {U K:Set E}(uo:IsOpen U)(sub:K⊆U)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U):
 GenuineCompactMaterialJetLimit U K (fun _=>f) f:=by
 apply genuineCompactMaterialJetLimit_of_its_original_normalized_word_price uo sub _ _ (fun _ _=>fs) fs
 exact fun _=>⟨0,le_rfl,fun _ _ _ _=>by simp⟩

private theorem mulFixedMaterialLimit {U K:Set E}(uo:IsOpen U)(kc:IsCompact K)(sub:K⊆U)
 (c:E→ℝ)(cs:ContDiffOn ℝ ∞ c U){g:ℝ→E→ℝ}{h:E→ℝ}(r:GenuineCompactMaterialJetLimit U K g h):
 GenuineCompactMaterialJetLimit U K (fun ε z=>c z*g ε z) (fun z=>c z*h z):=by
 refine ⟨fun ε ep=>cs.mul (r.smooth ε ep),cs.mul r.limit,?_⟩
 have q:=actualNH_multiplication_by_a_uniform_true_scaled_native_factor_preserves_the_same_original_error_weight U K uo sub (fun ε=>ε) (fun _=>c) (fun ε z=>g ε z-h z) (fun _ _=>cs)
   (fun ε ep=>(r.smooth ε ep).sub r.limit) (fixedMaterialWordBound uo kc sub c cs) r.rate
 have eq : (fun ε z=>c z*g ε z-c z*h z)=(fun ε=>c*(fun z=>g ε z-h z)):=by
   funext ε z; exact (mul_sub _ _ _).symm
 rw [eq];exact q

private theorem negMaterialLimit {U K:Set E}(uo:IsOpen U)(kc:IsCompact K)(sub:K⊆U)
 {g:ℝ→E→ℝ}{h:E→ℝ}(r:GenuineCompactMaterialJetLimit U K g h):
 GenuineCompactMaterialJetLimit U K (fun ε z=>-g ε z) (fun z=>-h z):=by
 simpa only [neg_one_mul] using mulFixedMaterialLimit uo kc sub (fun _=>-1) contDiffOn_const r

private theorem suppressedMaterialLimit {U K:Set E}(uo:IsOpen U)(kc:IsCompact K)(sub:K⊆U)
 {g:ℝ→E→ℝ}{h:E→ℝ}(r:GenuineCompactMaterialJetLimit U K g h):
 GenuineCompactMaterialJetLimit U K (fun ε z=>ε*g ε z) (fun _=>0):=by
 refine ⟨fun ε ep=>contDiffOn_const.mul (r.smooth ε ep),contDiffOn_const,?_⟩
 intro I
 obtain ⟨B,b,rate⟩:=r.rate I
 obtain ⟨C,c,bound⟩:=fixedMaterialWordBound uo kc sub h r.limit I
 refine ⟨B+C,add_nonneg b c,?_⟩
 intro ε ep z Z
 have a:=rate ε ep z Z
 rw [sameNativeSub U uo I (g ε) h (r.smooth ε ep) r.limit z (sub Z)] at a
 have h₁:|gncActualOrdinaryWord I h z|≤C:=by simpa only [mul_one] using bound ε ep z Z
 change |gncActualOrdinaryWord I (fun y=>ε*g ε y-0) z|≤_
 simp only [sub_zero]
 rw [sameNativeScale U uo I ε (g ε) (r.smooth ε ep) z (sub Z),abs_mul,abs_of_pos ep.1,mul_comm (B+C) ε]
 apply mul_le_mul_of_nonneg_left _ ep.1.le
 calc
   _=|(gncActualOrdinaryWord I (g ε) z-gncActualOrdinaryWord I h z)+gncActualOrdinaryWord I h z|:=by rw [sub_add_cancel]
   _≤_:=abs_add_le _ _
   _≤B+C:=add_le_add (a.trans ((mul_le_mul_of_nonneg_left ep.2.le b).trans_eq (mul_one _))) h₁

/-- On the actual receiving open room, every true covariant component has
the same linear word rate as the twelve Gaussian coefficient prices. In
particular the two radial-angular Maxwell entries are multiplied by ε,
not discarded as an unproved higher-order field. -/
theorem the_true_gaussian_and_maxwell_tensor_limits_are_uniformly_linear_in_every_full_material_word_on_the_actual_compact_window
 (U K Ω:Set E)(uo:IsOpen U)(kc:IsCompact K)(sub:K⊆U)
 (inc:∀ε∈Ioo (0:ℝ) 1,MapsTo (actualNHDilation ε) U Ω)
 (g F:Cov2)(a b c d f h q x y m n l:E→ℝ)
 (geom:EqOn (actualNHTailMetric a b c d f h) g Ω)(em:EqOn (actualDegenerateOriginalWrittenFaraday q x y m n l) F Ω)
 (all:∀u:E→ℝ,(u=a ∨ u=b ∨ u=c ∨ u=d ∨ u=f ∨ u=h ∨ u=q ∨ u=x ∨ u=y ∨ u=m ∨ u=n ∨ u=l)→
   GenuineCompactMaterialJetLimit U K (fun ε=>u ∘ actualNHDilation ε) (u∘actualNHReferenceRadialScaleCL 0)):
 let L:=actualNHReferenceRadialScaleCL 0
 let G₀:=actualNHTailMetric (a∘ L) (b∘ L) (c∘ L) (d∘ L) (f∘ L) (h∘ L)
 let F₀:=actualDegenerateOriginalWrittenFaraday (q∘ L) (x∘ L) (y∘ L) (fun _=>0) (fun _=>0) (l∘ L)
 ∀i j:Ix4,GenuineCompactMaterialJetLimit U K (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z i j) (fun z=>G₀ z i j)
  ∧ GenuineCompactMaterialJetLimit U K (fun ε z=>actualCoordinatePull (actualNHDilation ε) F z i j) (fun z=>F₀ z i j):=by
 intro L G₀ F₀ i j
 let D:=actualNHDilation
 let G:=fun ε=>actualNHTailMetric (a∘D ε) (b∘D ε) (c∘D ε) (d∘D ε) (f∘D ε) (h∘D ε)
 let H:=fun ε=>actualDegenerateOriginalWrittenFaraday (q∘D ε) (x∘D ε) (y∘D ε)
      (fun z=>ε*m (D ε z)) (fun z=>ε*n (D ε z)) (l∘D ε)
 have eg(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1)(z:E)(Z:z∈U): G ε z i j=actualCoordinatePull (D ε) g z i j:=by
   have V:=actualNH_same_native_dilation_keeps_all_gaussian_metric_coefficients ε ep.1.ne' a b c d f h
   change actualNHTailMetric (a∘D ε) (b∘D ε) (c∘D ε) (d∘D ε) (f∘D ε) (h∘D ε) z i j=_
   rw [←V,actualNH_same_native_dilation_covariant_two_slots,actualNH_same_native_dilation_covariant_two_slots,geom (inc ε ep Z)]
 have ef(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1)(z:E)(Z:z∈U): H ε z i j=actualCoordinatePull (D ε) F z i j:=by
   have rr:axisRead 1 (D ε z)=ε*axisRead 1 z:=(actualNH_same_native_dilation_axis_reads _ _).2.1
   rw [actualNH_same_native_dilation_covariant_two_slots,←em (inc ε ep Z)]
   fin_cases i <;> fin_cases j <;>
     simp [H,actualDegenerateOriginalWrittenFaraday,actualNHDilationWeights,Function.comp_apply,rr,D] <;>
     field_simp [ep.1.ne'] <;> ring
 have cong {g g':ℝ→E→ℝ}{f:E→ℝ}(r:GenuineCompactMaterialJetLimit U K g f)(eq:∀ε∈Ioo (0:ℝ) 1,EqOn (g ε) (g' ε) U):GenuineCompactMaterialJetLimit U K g' f:=by
   refine ⟨fun ε ep=>(r.smooth ε ep).congr (eq ε ep).symm,r.limit,?_⟩
   intro I
   obtain ⟨B,Bp,rate⟩:=r.rate I
   refine ⟨B,Bp,fun ε ep z Z=>?_⟩
   rw [actualNH_native_word_agrees_on_the_same_open_room U uo I (fun y=>g' ε y-f y) (fun y=>g ε y-f y) (fun y hy=>congrArg (fun t:ℝ=>t-f y) ((eq ε ep hy).symm)) (sub Z)]
   exact rate ε ep z Z
 have rad {t:ℝ→E→ℝ}{v:E→ℝ}(h:GenuineCompactMaterialJetLimit U K t v):=mulFixedMaterialLimit uo kc sub (axisRead 1) (axisRead 1).contDiff.contDiffOn h
 have a':=rad (rad (all a (by tauto)))
 have b':=rad (all b (by tauto));have c':=rad (all c (by tauto))
 have d':=all d (by tauto); have f':=all f (by tauto);have h':=all h (by tauto)
 have cn(t:ℝ):=fixedMaterialLimit uo sub (fun _=>t) contDiffOn_const
 have gR:GenuineCompactMaterialJetLimit U K (fun ε z=>G ε z i j) (fun z=>G₀ z i j):=by
   fin_cases i <;> fin_cases j <;> first |exact a'|exact b'|exact c'|exact d'|exact f'|exact h'|exact cn 0|exact cn 1
 have q':=all q (by tauto);have x':=rad (all x (by tauto));have y':=rad (all y (by tauto))
 have m':=suppressedMaterialLimit uo kc sub (all m (by tauto));have n':=suppressedMaterialLimit uo kc sub (all n (by tauto));have l':=all l (by tauto)
 have neg{p:ℝ→E→ℝ}{v:E→ℝ}(r:GenuineCompactMaterialJetLimit U K p v):=negMaterialLimit uo kc sub r
 have F₁:GenuineCompactMaterialJetLimit U K (fun ε z=>H ε z i j) (fun z=>F₀ z i j):=by
   fin_cases i <;> fin_cases j <;> first |exact cn 0|exact q'|exact x'|exact y'|exact m'|exact n'|exact l'|exact neg q'|exact neg x'|exact neg y'|exact neg l'|exact neg m'|exact neg n'
 exact ⟨cong gR eg,cong F₁ ef⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_gaussian_and_maxwell_tensor_limits_are_uniformly_linear_in_every_full_material_word_on_the_actual_compact_window
