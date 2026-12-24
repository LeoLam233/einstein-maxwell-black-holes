import C30RSeatEndsOneCountedDegenerateEinsteinMaxwellHorizonHasASingleActualBalanceConstantOnItsOwnConnectedAngularComponentWithItsOriginalElectromagneticChargeAndMaterialDriftR2
import C30RSeatEndsAtEveryPointOfTheSameDegeneratePhysicalHorizonANonnegativeBalanceMakesItsOwnLaplacianNonnegativeAndEqualityForcesTheFlatUnchargedScreen
import C30RSeatEndsTheLaplacianOnTheOriginalCountedHorizonIsTheDivergenceOfItsOwnMetricGradientDensityAndCannotRemainNonnegativeUnlessTheActualScalarIsConstant
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

private def trueHorizonDataRestrictedToItsInnerEquationRoom {U V:Set E}(A:ActualSmoothNHWrittenData U)(s:V⊆U):ActualSmoothNHWrittenData V:=
 ⟨A.ellV,A.h₁,A.h₂,A.a,A.b,A.c,A.ψ,A.ζ,A.ellC.mono s,A.h₁C.mono s,A.h₂C.mono s,A.aC.mono s,A.bC.mono s,A.cC.mono s,A.ψC.mono s,A.ζC.mono s,fun z hz=>A.positive z (s hz),fun z hz=>A.time z (s hz),fun z hz=>A.radial z (s hz)⟩

private theorem the_same_norm {U:Set E}(A:ActualSmoothNHWrittenData U)(B:Set Y)(bo:IsOpen B)(g:Y→ℝ)(gs:ContDiffOn ℝ ∞ g B):
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 let Γ:=g ∘ P
 let p:=fun i=>D i Γ
 let w:=fun i (z:E)=>p i z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 ∀y∈B,chargedNativePhysicalDriftNorm A g y=originalNHNativeNormSquare A w (L y):=by
 intro L P Γ p w y hy
 let b:=trueChargedAngularBasis
 have xy:P (L y)=y:=by ext <;> simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have basis(i:Fin 2):P (eAxis (actualNHScreenIx i))=b i:=by
   fin_cases i <;> ext <;> simp [P,b,trueChargedAngularBasis,actualNHScreenIx,chargedGaussianAngleProjection,axisRead,eAxis]
 have d(i:Fin 2):p i (L y)=fderiv ℝ g y (b i):=by
   have dg:DifferentiableAt ℝ g (P (L y)):=by rw [xy];exact (gs.contDiffAt (bo.mem_nhds hy)).differentiableAt (by simp)
   change fderiv ℝ (g ∘ P) (L y) (eAxis (actualNHScreenIx i))=_
   rw [(dg.hasFDerivAt.comp (L y) P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,xy,basis]
 let η:=chargedNativePhysicalDriftOneForm A g y
 have row(i:Fin 2):η (b i)=w i (L y):=by
   change fderiv ℝ g y (b i)+g y*chargedPhysicalDrift A (L y) (b i)=p i (L y)+g (P (L y))*actualNHScreenOneForm A.h₁ A.h₂ i (L y)
   rw [d,xy];fin_cases i <;> simp [b,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,actualNHScreenOneForm]
 exact (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y η w row).2

/-- The only nonnegative case left by the actual physical horizon equations
and the compact divergence theorem is flatness of its own angular metric. -/
theorem the_global_constant_balance_of_the_true_zero_gravity_end_is_negative_unless_the_very_same_original_positive_screen_is_flat_and_its_drift_and_charge_and_density_differential_vanish
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 let e:=fun i:C=>chartAt Y i
 let g:=fun i:C=>Γ ∘ (e i).symm
 let room:=fun i:C=>Metric.ball (e i i) (A i).d
 let L:=chargedGaussianAngleInjection
 ∃a₀:ℝ,(∀i y,y∈room i→actualNativeHorizonWrittenBalance (A i).A (g i) y=a₀) ∧
 (a₀<0 ∨ (a₀=0 ∧ (∀x y,Γ x=Γ y) ∧
  ∀i y,y∈room i→let h:=(A i).A;let z:=L y
    chargedNativePhysicalDriftNorm h (g i) y=0 ∧ actualNHScreenElectromagneticPotential h.ψ h.a h.b h.c h.ζ z=0 ∧
    (∀k,actualNHScreenOneForm h.h₁ h.h₂ k z=0) ∧ ∀k l,actualNHNativeScreenRicci h.a h.b h.c z k l=0)):=by
 classical
 intro e g O L
 obtain ⟨a₀,balance⟩:=the_same_actual_original_Einstein_Maxwell_end_has_a_single_angularly_constant_native_balance_read_from_its_own_quadratic_lapse_and_material_drift A owns Γ gs gp pde
 refine ⟨a₀,balance,?_⟩
 by_cases neg:a₀<0
 · exact Or.inl neg
 right
 have nonneg:=le_of_not_gt neg
 let P:=chargedGaussianAngleProjection
 have tgt(i:C){y:Y}(hy:y∈O i):y∈(e i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C):ContDiffOn ℝ ∞ (g i) (O i):=by
   intro y hy
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((e i).open_target.mem_nhds (tgt i hy))))).contDiffWithinAt
 have Wzero:=the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle A owns Γ gs gp pde
 let div:=fun (i:C) (y:Y)=>∑k:Fin 2,fderiv ℝ (actualNativeHarmonicScalarFlux (A i).A (g i) k) y (trueChargedAngularBasis k)
 have law(i:C)(y:Y)(hy:y∈O i):
     0≤div i y ∧ (div i y=0→a₀=0 ∧ let A' :=(A i).A;let z:=L y
       chargedNativePhysicalDriftNorm A' (g i) y=0 ∧ actualNHScreenElectromagneticPotential A'.ψ A'.a A'.b A'.c A'.ζ z=0 ∧
       (fderiv ℝ (g i) y=0→(∀k,actualNHScreenOneForm A'.h₁ A'.h₂ k z=0) ∧ ∀k l,actualNHNativeScreenRicci A'.a A'.b A'.c z k l=0)):=by
   let R:=A i
   let V:=originalChargedGaussianWrittenRoom R.w (O i)
   let U:=originalChargedGaussianWrittenRoom R.δ R.O
   have op:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
   have sub:V⊆U:=by intro z hz;exact ⟨⟨(neg_le_neg R.width).trans_lt hz.1.1,hz.1.2.trans_le R.width⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall hz.2.2)⟩
   let B:=trueHorizonDataRestrictedToItsInnerEquationRoom R.A sub
   have proj:MapsTo P V (O i):=fun z hz=>hz.2.2
   have axis:MapsTo L (O i) V:=by
     intro t ht
     have coord:actualSingleNullCollarRead (L t)=(0,0,t):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
     change actualSingleNullCollarRead (L t)∈Ioo (-R.w) R.w×ˢ((univ:Set ℝ)×ˢO i)
     rw [coord];exact ⟨⟨neg_lt_zero.mpr R.positive.1,R.positive.1⟩,mem_univ _,ht⟩
   let f:=g i ∘ P
   let p:=fun k=>D k f
   let w:=fun k (z:E)=>p k z+f z*actualNHScreenOneForm B.h₁ B.h₂ k z
   let v:=originalNHNativeRaised B w
   let h:=fun k l (z:E)=>actualNHScreenInverse B.a B.b B.c z k l
   have em(z:E)(hz:z∈V):EinsteinMaxwellAt B.metric B.field z:=(R.equation z hz).1
   obtain ⟨gr,trace⟩:=the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon B op Metric.isOpen_ball proj axis (owns i).2 (g i) (reg i) (pde i)
   let n:=originalNHNativeNormSquare B w
   let zf:=fun z:E=>f z*B.ellV z-n z/f z
   have xy(t:Y):P (L t)=t:=by ext <;>simp [P,L,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have work(t:Y)(ht:t∈O i):(∑k:Fin 2,v k (L t)*p k (L t))=0:=by
     have wd:=differentiating_the_actual_angular_density_in_its_own_native_drift_is_the_literal_old_raised_covector_applied_to_that_same_density_on_the_zero_section B (O i) Metric.isOpen_ball (g i) (reg i) t ht
     rw [Fin.sum_univ_two];exact wd.symm.trans (Wzero i t ht)
   let x:=L y
   have here:x∈V:=axis hy
   have real:=(owns i).1.2.2.2.2.2 x (sub here)
   have axis0:axisRead 1 x=0:=by simp [x,L,chargedGaussianAngleInjection,axisRead,eAxis]
   have nread:chargedNativePhysicalDriftNorm R.A (g i) y=n x:=the_same_norm B (O i) Metric.isOpen_ball (g i) (reg i) y hy
   have bal:zf x=a₀:=by
     have old:=balance i y hy
     change g i y*B.ellV x-chargedNativePhysicalDriftNorm R.A (g i) y/g i y=a₀ at old
     change g i (P (L y))*B.ellV x-n x/g i (P (L y))=a₀
     rwa [xy,←nread]
   let Δ:=∑k:Fin 2,∑l:Fin 2,h k l x*originalNHNativeCovectorDerivative B p k l x
   let rho:=actualNHScreenDensity B.a B.b B.c x
   have rpos:0<rho:=Real.sqrt_pos.mpr (B.positive x here)
   have result:=the_true_Gaussian_balance_gives_a_positive_Laplacian_source_and_its_exact_unpaid_flat_exception_at_each_original_angular_point B op x here axis0 real.1 (em x here) f gr (gp _) (trace x here) (work y hy) (nonneg.trans bal.ge)
   have lawD:div i y=rho*Δ:=the_actual_charged_angular_laplacian_of_a_smooth_scalar_in_its_unchanged_Gaussian_room_is_the_divergence_of_its_genuine_metric_gradient_density B op (O i) Metric.isOpen_ball axis f gr (g i) (fun t _=>by change g i t=g i (P (L t));rw [xy]) y hy
   refine ⟨(mul_nonneg rpos.le result.1).trans lawD.ge,?_⟩
   intro hz
   have dz:Δ=0:=(mul_eq_zero.mp (lawD.symm.trans hz)).resolve_left rpos.ne'
   obtain ⟨z₀,w₀,charge,all⟩:=result.2 dz
   refine ⟨bal.symm.trans z₀,nread.trans w₀,charge,?_⟩
   intro grad
   apply all
   intro k
   have df:DifferentiableAt ℝ (g i) (P x):=by change DifferentiableAt ℝ (g i) (P (L y));rw [xy];exact ((reg i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
   change fderiv ℝ ((g i) ∘ P) x (eAxis (actualNHScreenIx k))=0
   rw [(df.hasFDerivAt.comp x P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
   change fderiv ℝ (g i) (P (L y)) _=0;rw [xy,grad];rfl
 obtain ⟨zdiv,grad⟩:=on_the_same_counted_compact_physical_angular_component_a_nonnegative_native_scalar_Laplacian_forces_its_own_gradient_divergence_and_differential_to_vanish A (fun i=>(owns i).1) Γ gs (fun i y hy=>(law i y hy).1)
 let i:C:=Classical.choice inferInstance
 have center:e i i∈O i:=Metric.mem_ball_self (A i).positive.2
 refine ⟨((law i (e i i) center).2 (zdiv i (e i i) center)).1,an_actual_smooth_scalar_with_all_angular_derivatives_zero_has_one_value_on_its_original_connected_material_horizon A Γ gs grad,?_⟩
 intro k y hy
 obtain ⟨_,an,pot,rows⟩:=(law k y hy).2 (zdiv k y hy)
 exact ⟨an,pot,rows (grad k y hy)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_global_constant_balance_of_the_true_zero_gravity_end_is_negative_unless_the_very_same_original_positive_screen_is_flat_and_its_drift_and_charge_and_density_differential_vanish
