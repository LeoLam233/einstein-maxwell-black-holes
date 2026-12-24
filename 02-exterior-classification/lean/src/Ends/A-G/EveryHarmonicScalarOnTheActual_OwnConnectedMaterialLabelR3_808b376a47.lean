import C30RSeatEndsTheActualCountedDegenerateEinsteinMaxwellHorizonHasZeroWeightedShearAndBothZeroMagneticDefectsForEveryOriginalSolenoidalPositiveDensityOnItsOwnCompactAngleR2
import C30RSeatEndsTheActualMeasuredHorizonCarriesTheIntrinsicGradientOfEverySmoothScalarAndAppliesCompactStokesToAnyOneOfItsPhysicalTangentCurrents
open Set Function Filter MeasureTheory
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S : Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

def actualNativeHarmonicScalarFlux {O:Set E}(A:ActualSmoothNHWrittenData O)(g:Y→ℝ)(k:Fin 2)(y:Y):ℝ:=
 let L:=chargedGaussianAngleInjection
 let v:=nativeMetricDensityGradient A g y
 actualNHScreenDensity A.a A.b A.c (L y)*(if k=0 then v.1 else v.2)

private theorem posForm (a b c s t:ℝ)(ha:0<a)(det:0<a*c-b^2):
 let K:=(s*((c*s-b*t)/(a*c-b^2))+t*((a*t-b*s)/(a*c-b^2)))
 0≤K ∧ (K=0→s=0 ∧ t=0):=by
 intro K
 have id:a*(a*c-b^2)*K=(a*t-b*s)^2+(a*c-b^2)*s^2:=by dsimp [K];field_simp [det.ne'];ring
 have hk:=mul_pos ha det
 have B:=mul_nonneg det.le (sq_nonneg s)
 constructor
 · by_contra! h
   have bad:=mul_neg_of_pos_of_neg hk h
   linarith only [id,bad,B,sq_nonneg (a*t-b*s)]
 · intro hz
   rw [hz,mul_zero] at id
   have hs:s=0:=by
     by_contra ne
     have b₀:=mul_pos det (sq_pos_of_ne_zero ne)
     linarith only [id,b₀,sq_nonneg (a*t-b*s)]
   rw [hs] at id
   simp only [mul_zero,sub_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at id
   have at0:a*t=0:=by nlinarith only [id]
   exact ⟨hs,(mul_eq_zero.mp at0).resolve_left ha.ne'⟩

private theorem jetMul(g h:Y→ℝ)(y q:Y)(gs:DifferentiableAt ℝ g y)(hs:DifferentiableAt ℝ h y):
 fderiv ℝ (fun b=>g b*h b) y q=fderiv ℝ g y q*h y+g y*fderiv ℝ h y q:=by
 rw [show fderiv ℝ (fun b=>g b*h b) y=_ from (gs.hasFDerivAt.mul hs.hasFDerivAt).fderiv]
 simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

theorem any_smooth_scalar_with_vanishing_native_gradient_density_divergence_on_the_actual_compact_charged_horizon_has_zero_differential_in_all_its_original_angular_rooms
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (physical:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
 (f:C→ℝ)(fs:ContMDiff PC RModel ∞ f):
 let c:=fun i:C=>chartAt Y i;let O:=fun i:C=>Metric.ball (c i i) (A i).d
 let g:=fun i:C=>f ∘ (c i).symm
 let F:=fun i k=>actualNativeHarmonicScalarFlux (A i).A (g i) k
 (∀i y,y∈O i→(∑k:Fin 2,fderiv ℝ (F i k) y (trueChargedAngularBasis k))=0)→
 ∀i y,y∈O i→fderiv ℝ (g i) y=0:=by
 intro c O g F harm
 let L:=chargedGaussianAngleInjection
 let ρ:=fun i y=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (L y)
 let v:=fun i y=>nativeMetricDensityGradient (A i).A (g i) y
 let T:=fun i k (y:Y)=>g i y*F i k y
 let b:=trueChargedAngularBasis
 let div:=fun (W:C→Fin 2→Y→ℝ) i y=>∑k:Fin 2,fderiv ℝ (W i k) y (b k)
 have tar(i:C){y:Y}(hy:y∈O i):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have amem(i:C){y:Y}(hy:y∈O i):L y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have kk:actualSingleNullCollarRead (L y)=(0,0,y):=by ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have pos:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,kk]
   exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hy)⟩
 have reg(i:C){y:Y}(hy:y∈O i):ContDiffAt ℝ ∞ (g i) y:=
   contMDiffAt_iff_contDiffAt.mp ((fs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (tar i hy))))
 have openG(i:C):IsOpen (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=by
   exact (isOpen_Ioo.prod (isOpen_univ.prod (A i).op)).preimage actualSingleNullCollarRead.continuous
 have sf(i:C)(k:Fin 2){y:Y}(hy:y∈O i):ContDiffAt ℝ ∞ (F i k) y:=by
   let h:=(A i).A
   have ax:L y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=amem i hy
   have r{u:E→ℝ}(s:ContDiffOn ℝ ∞ u (originalChargedGaussianWrittenRoom (A i).δ (A i).O)):ContDiffAt ℝ ∞ (fun z:Y=>u (L z)) y:=(s.contDiffAt ((openG i).mem_nhds ax)).comp y L.contDiff.contDiffAt
   have sd(k:Fin 2):ContDiffAt ℝ ∞ (fun z=>fderiv ℝ (g i) z (b k)) y:=((reg i hy).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   have det:gncScreenDet (h.a (L y)) (h.b (L y)) (h.c (L y))≠0:=(h.positive _ ax).ne'
   have de:ContDiffAt ℝ ∞ (fun z:Y=>gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z))) y:=((r h.aC).mul (r h.cC)).sub ((r h.bC).pow 2)
   fin_cases k
   · change ContDiffAt ℝ ∞ (fun z:Y=>actualNHScreenDensity h.a h.b h.c (L z)*((h.c (L z)*fderiv ℝ (g i) z (b 0)-h.b (L z)*fderiv ℝ (g i) z (b 1))/gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z)))) y
     exact (r h.screen_volume_smooth).mul ((((r h.cC).mul (sd 0)).sub ((r h.bC).mul (sd 1))).div de det)
   · change ContDiffAt ℝ ∞ (fun z:Y=>actualNHScreenDensity h.a h.b h.c (L z)*((h.a (L z)*fderiv ℝ (g i) z (b 1)-h.b (L z)*fderiv ℝ (g i) z (b 0))/gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z)))) y
     exact (r h.screen_volume_smooth).mul ((((r h.aC).mul (sd 1)).sub ((r h.bC).mul (sd 0))).div de det)
 obtain ⟨X,frame⟩:=every_actual_smooth_angular_scalar_has_one_intrinsic_gradient_with_the_true_reads_in_the_same_native_horizon_rooms A f fs
 have weighted(i x:C)(hx:x∈(c i).source)(hy:(c i) x∈O i):
    ρ i ((c i) x) • (mfderiv PC PC (c i) x) (f x • X x)=(T i 0 ((c i) x),T i 1 ((c i) x)):=by
   rw [map_smul,frame i x hx hy]
   have z:g i ((c i) x)=f x:=congrArg f ((c i).left_inv hx)
   change ρ i ((c i) x) • (f x • v i ((c i) x))=(g i ((c i) x)*(ρ i ((c i) x)*(v i ((c i) x)).1),g i ((c i) x)*(ρ i ((c i) x)*(v i ((c i) x)).2))
   rw [z];apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
 have energy(i:C)(y:Y)(hy:y∈O i):
    div T i y=ρ i y*(fderiv ℝ (g i) y (b 0)*(v i y).1+fderiv ℝ (g i) y (b 1)*(v i y).2):=by
   have A₀:=jetMul (g i) (F i 0) y (b 0) ((reg i hy).differentiableAt (by simp)) ((sf i 0 hy).differentiableAt (by simp))
   have A₁:=jetMul (g i) (F i 1) y (b 1) ((reg i hy).differentiableAt (by simp)) ((sf i 1 hy).differentiableAt (by simp))
   have hz:=harm i y hy;change (∑k:Fin 2,fderiv ℝ (F i k) y (b k))=0 at hz;rw [Fin.sum_univ_two] at hz
   dsimp only [div,T];rw [Fin.sum_univ_two,A₀,A₁]
   change _*(ρ i y*(v i y).1)+_+(_*(ρ i y*(v i y).2)+_)=_
   linear_combination (g i y)*hz
 have positiveForm(i:C)(y:Y)(hy:y∈O i):
     let s:=fderiv ℝ (g i) y (b 0);let t:=fderiv ℝ (g i) y (b 1);let norm:=s*(v i y).1+t*(v i y).2
     0≤norm ∧ (norm=0→s=0 ∧ t=0):=by
   let h:=(A i).A
   have real:=(physical i).2.2.2.2.2 _ (amem i hy)
   exact posForm (h.a (L y)) (h.b (L y)) (h.c (L y)) _ _ real.1 real.2
 have ρpos(i:C)(y:Y)(hy:y∈O i):0<ρ i y:=Real.sqrt_pos.mpr ((A i).A.positive _ (amem i hy))
 have vanish:=the_intrinsic_native_metric_density_of_the_same_actual_counted_horizon_applies_compact_Stokes_to_an_arbitrary_single_physical_tangent_current A (fun x=>f x • X x) T (fun i k y hy=>((reg i hy).mul (sf i k hy)).contDiffWithinAt) weighted (fun i y hy=>by change 0≤div T i y;rw [energy i y hy];exact mul_nonneg (ρpos i y hy).le (positiveForm i y hy).1)
 intro i y hy
 have zero:div T i y=0:=vanish i y hy
 rw [energy i y hy] at zero
 obtain ⟨z₀,z₁⟩:=(positiveForm i y hy).2 ((mul_eq_zero.mp zero).resolve_left (ρpos i y hy).ne')
 apply ContinuousLinearMap.ext;intro q
 have dec:q=q.1 • b 0+q.2 • b 1:=by ext <;> simp [b,trueChargedAngularBasis]
 calc
   fderiv ℝ (g i) y q=fderiv ℝ (g i) y (q.1 • b 0+q.2 • b 1):=congrArg _ dec
   _=0:=by rw [map_add,map_smul,map_smul,z₀,z₁];simp
   _=(0:Y→L[ℝ]ℝ) q:=rfl

theorem an_actual_smooth_scalar_with_all_angular_derivatives_zero_has_one_value_on_its_original_connected_material_horizon
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (f:C→ℝ)(fs:ContMDiff PC RModel ∞ f)
 (zero:∀i y,y∈Metric.ball (chartAt Y i i) (A i).d→fderiv ℝ (f ∘ (chartAt Y i).symm) y=0):
 ∀x y,f x=f y:=by
 have lc:IsLocallyConstant f:=(IsLocallyConstant.iff_eventually_eq f).2 (by
   intro x
   let e:=chartAt Y x
   let O:=Metric.ball (e x) (A x).d
   have base:x∈e.source:=mem_chart_source _ _
   have tar:O⊆e.target:=fun y hy=>(A x).sub ((A x).ball (Metric.ball_subset_closedBall hy))
   have ds:DifferentiableOn ℝ (f∘e.symm) O:=by
     intro y hy;exact (contMDiffAt_iff_contDiffAt.mp ((fs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=x)).contMDiffAt (e.open_target.mem_nhds (tar hy))))).differentiableAt (by simp) |>.differentiableWithinAt
   have hx:e x∈O:=Metric.mem_ball_self (A x).positive.2
   have con:=e.continuousOn.continuousAt (e.open_source.mem_nhds base)
   filter_upwards [e.open_source.mem_nhds base,con (Metric.isOpen_ball.mem_nhds hx)] with y sy hy
   have raw: (f∘e.symm) (e y)=(f∘e.symm) (e x):=Metric.isOpen_ball.is_const_of_fderiv_eq_zero ((convex_ball _ _).isPreconnected) ds (fun z hz=>zero x z hz) hy hx
   simpa only [Function.comp_apply,e.left_inv sy,e.left_inv base] using raw)
 exact lc.apply_eq_of_preconnectedSpace
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_smooth_scalar_with_vanishing_native_gradient_density_divergence_on_the_actual_compact_charged_horizon_has_zero_differential_in_all_its_original_angular_rooms
#print axioms EMClassification.C30RSeatEnds.an_actual_smooth_scalar_with_all_angular_derivatives_zero_has_one_value_on_its_original_connected_material_horizon
