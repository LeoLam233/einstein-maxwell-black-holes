import _native_ldh_flux_15.C30RSeatFluxPhysicalSignedADM
import _native_ldh_flux_15.C30RSeatFluxCalibration
import integration_tod3.SpinActualOneBareOriginalInputControlsTheFourRealReciprocalErnstAndMaxwellRatiosAndTheirEntireFirstJetsInEveryDirectionAtItsTrueMassAndPhase
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_ERNST_PRESSURE_GEOMETRY_AND_SHIFT_R2
import integration_tod3.SpinActualTheGenuineOriginalUnscaledSpacetimeFixesThePositiveErnstLapseAtItsReciprocalADMMassOnTheWholeNativeOuterEnd

/-! Unscaled original mass and arbitrary physical duality phase, using the actual
manuscript sign of the first real Maxwell potential. All four potential prices,
their differentiability, the lapse ratio and uniform inverse-metric bounds follow
from the original stationary ADM record. The residual graph and metric data are
stated explicitly and are not represented as closed. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux StationaryRicci
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
variable {M Surf:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Surf] [ChartedSpace SpaceModel Surf] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ Surf]

theorem physical_positive_original_square_recovers_the_Killing_lapse
    {V:Set SpaceTimeModel} (C:RestActualStationaryChart V) (ψ:SpaceTimeModel→ℝ) (τ:ℝ) (q:ℂ) (q1:Complex.normSq q=1) (y:SpaceModel) (L:ℝ) (lp:0<L):
    let Er:=fun z=>C.ernst ψ (restTimeWrittenSlice τ z)
    let Φ:=fun z=>q*C.complexPotential (restTimeWrittenSlice τ z)
    let P:=actualWeakErnstP Er y
    let a:=actualWeakErnstC Er Φ y
    L^2=P.re^2+(-P.im)^2+a.re^2+a.im^2-1→
    actualWeakErnstU Er y≠0 ∧ L=Real.sqrt (-C.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq ((1-Er y)/2)):=by
  intro Er Φ P a h
  have U0:actualWeakErnstU Er y≠0:=by
    intro z
    have p:P= -1:=by simp [P,actualWeakErnstP,z]
    have c:a=0:=by simp [a,actualWeakErnstC,z]
    rw [p,c] at h
    norm_num at h
    nlinarith only [h,sq_pos_of_pos lp]
  let Cq:=C.toActualChargePhase q q1
  have ec:(fun z=>Cq.ernst ψ (restTimeWrittenSlice τ z))=Er:=funext (fun z=>(rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C q q1 ψ _).2)
  have pc:(fun z=>Cq.complexPotential (restTimeWrittenSlice τ z))=Φ:=funext (fun z=>(rest_mass_actual_unit_phase_same_Ernst_and_rotated_Phi C q q1 ψ _).1)
  have read:=actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse Cq ψ τ y
  try dsimp only at read
  rw [ec,pc] at read
  have orig:= (read U0).1
  change P.re^2+(-P.im)^2+a.re^2+a.im^2-1= -C.metric (restTimeWrittenSlice τ y) 0 0/Complex.normSq ((1-Er y)/2) at orig
  refine ⟨U0,?_⟩
  rw [←orig,←h,Real.sqrt_sq lp.le]

theorem physical_original_nonzero_U_has_all_four_real_differentials
    (Er Φ:SpaceModel→ℂ) (x:SpaceModel) (ed:DifferentiableAt ℝ Er x) (fd:DifferentiableAt ℝ Φ x) (u0:actualWeakErnstU Er x≠0):
    DifferentiableAt ℝ (fun z=>(actualWeakErnstP Er z).re) x ∧ DifferentiableAt ℝ (fun z=> -(actualWeakErnstP Er z).im) x ∧
      DifferentiableAt ℝ (fun z=>(actualWeakErnstC Er Φ z).re) x ∧ DifferentiableAt ℝ (fun z=>(actualWeakErnstC Er Φ z).im) x:=by
  have U:(actualWeakErnstU Er)=fun z=>(2:ℝ)⁻¹ • ((1:ℂ)-Er z):=by
    funext z;unfold actualWeakErnstU;rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
  have Ud:DifferentiableAt ℝ (actualWeakErnstU Er) x:=by rw [U];exact (ed.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  have p:DifferentiableAt ℝ (actualWeakErnstP Er) x:=(Ud.inv u0).sub_const 1
  have c:DifferentiableAt ℝ (actualWeakErnstC Er Φ) x:=by
    have iv:DifferentiableAt ℝ (fun z=>(actualWeakErnstU Er z)⁻¹) x:=Ud.inv u0
    apply (fd.mul iv).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show Φ z/actualWeakErnstU Er z=Φ z*(actualWeakErnstU Er z)⁻¹ from div_eq_mul_inv _ _)
  exact ⟨Complex.reCLM.differentiableAt.comp x p,(Complex.imCLM.differentiableAt.comp x p).neg,Complex.reCLM.differentiableAt.comp x c,Complex.imCLM.differentiableAt.comp x c⟩

structure PhysicalSignedOriginalRimRegistration
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L μ:ℝ):Prop where
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (gC y) (Λ y) S.n X L ‖μ⁻¹ • y‖
  re:S.p=(actualWeakErnstP Er y).re
  first:S.a=(actualWeakErnstC Er Φ y).re
  second:S.j=(actualWeakErnstC Er Φ y).im
  square:(fun x=>(Λ x)^2)=ᶠ[𝓝 y] fun x=>(actualWeakErnstP Er x).re^2+(-(actualWeakErnstP Er x).im)^2+(actualWeakErnstC Er Φ x).re^2+(actualWeakErnstC Er Φ x).im^2-1
  shift:sq3 X-S.n^2= -((Λ y)^2)
  maxwell:let d:=fun f=>actualNativeFrameD gC f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=(-S.n) • S.E₁+cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:TV y=(actualSpinFrame (gC y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:ZV y=(actualSpinFrame (gC y)).mulVec (cross3 X S.c)



theorem physical_original_four_price_monotonicity
    (Er Φ:SpaceModel→ℂ) (β:ℂ) (x:SpaceModel) (K L:ℝ) (one:1≤‖x‖) (kl:K≤L)
    (J:ActualOuterErnstFourRealPrices Er Φ β K x):ActualOuterErnstFourRealPrices Er Φ β L x:=by
  let r:=‖x‖
  let l:=1+Real.log r
  have l0:0≤l:=by dsimp only [l,r];linarith only [Real.log_nonneg one]
  have r0:0≤r:=norm_nonneg _
  have k:K*l≤L*l:=mul_le_mul_of_nonneg_right kl l0
  obtain ⟨p,b,a,j,g⟩:=J
  refine ⟨p.trans k,b.trans k,a.trans kl,j.trans kl,?_⟩
  intro i
  obtain ⟨ey,by₁,ay,jy⟩:=g i
  exact ⟨ey.trans (div_le_div_of_nonneg_right k r0),by₁.trans (div_le_div_of_nonneg_right k r0),ay.trans (div_le_div_of_nonneg_right k (sq_nonneg _)),jy.trans (div_le_div_of_nonneg_right k (sq_nonneg _))⟩

theorem physical_original_rim_uses_its_own_ADM_estimates
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (A B K μ:ℝ) (kB:K≤B) (aB:A≤B) (two:2≤B)
    (J:PhysicalSignedOriginalRimRegistration gC TV ZV Er Φ Λ S E X y A μ)
    (sy:∀i j,gC y i j=gC y j i) (po:∀v:V3,v≠0→0<spinPhysicalQuadratic (gC y) v)
    (cal:let s:=‖μ⁻¹ • y‖
      1≤s ∧ s/2≤Λ y ∧ Λ y≤2*s ∧ (∀i j,|(s^2 • gC y) i j|≤2) ∧ (∀i j,|((s^2 • gC y)⁻¹) i j|≤2))
    (priced:ActualOuterErnstFourRealPrices (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β K (μ⁻¹ • y))
    (ld:DifferentiableAt ℝ Λ y) (ed:DifferentiableAt ℝ Er y) (fd:DifferentiableAt ℝ Φ y) (u0:actualWeakErnstU Er y≠0):
    PhysicalPotGradOriginalRows gC TV ZV Er Φ β Λ S E X y B μ:=by
  obtain ⟨one,lo,hi,h,inv⟩:=cal
  have n:Λ y≤S.n:=by
    by_contra! bad
    have q:=mul_pos (sub_pos.mpr bad) (show 0<Λ y+S.n by linarith only [bad,S.lapse_nonneg])
    nlinarith only [q,J.shift,norm_sq3_nonneg X]
  obtain ⟨pd,bd,ad,jd⟩:=physical_original_nonzero_U_has_all_four_real_differentials Er Φ y ed fd u0
  refine ⟨actual_native_spin_h_det_unit _ sy po,sy,po,h,inv,physical_original_four_price_monotonicity _ _ β _ K B one kB priced,lo,hi.trans (mul_le_mul_of_nonneg_right two (norm_nonneg _)),n,?_,J.re,J.first,J.second,J.square,ld,pd,bd,ad,jd,J.shift,J.maxwell,J.Ereal,J.Zreal⟩
  obtain ⟨G,γ,V,v,xc,w,wp,u,gi,gg,gv,vb,hs,sh,lp,pp,nat⟩:=J.graph.chart
  exact ⟨G,γ,V,v,xc,w,wp,u,gi,gg,gv,(fun i=>(vb i).trans (mul_le_mul_of_nonneg_right aB (Real.rpow_nonneg (norm_nonneg _) _))),hs,sh,lp,pp,nat⟩

theorem physical_original_H_ADM_and_the_paper_signed_graph_pay_both_scalar_rim_limits
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)(TV ZV:SpaceModel→Tangent)
    (S:V→ActualPairSlot)(e X ν:V→V3)(ell:SpaceModel→ℝ)(v w:V→ℝ)(A:ℝ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (geom:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧
      (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x) ∧
      0<ell (y j) ∧ DifferentiableAt ℝ ell (y j))
    (conf:Tendsto (fun j=>(ell (y j))^2 • g (y j)) f (𝓝 1))
    (v0:Tendsto (fun j=>(v j)^2-ell (y j)) f (𝓝 0))(w0:Tendsto (fun j=>(w j)^2) f (𝓝 0))
    (nrm:∀ᶠj in f,sq3 (ν j)=1):
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    (∀ᶠj in f,PhysicalSignedOriginalRimRegistration
      g TV ZV Er Φ ell (S j) (e j) (X j) (y j) A μ) →
    (∀ᶠj in f,(S j).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
    Tendsto (fun j=>testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j)-
      (2:ℝ) • actualNativeFrameD g ell (y j)) f (𝓝 0) ∧
    Tendsto (fun j=>dot3 (ν j) (testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j))-
      2*dot3 (ν j) (actualNativeFrameD g ell (y j))) f (𝓝 0) := by
  intro μ C ψ Er Φ raw
  let β:=phase*((O.critical.coefficient (.inr false):ℂ)+Complex.I*(O.critical.coefficient (.inr true):ℂ))/(μ:ℂ)
  let lsrc:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq ((1-Er z)/2))
  have id:∀ᶠj in f,actualWeakErnstU Er (y j)≠0 ∧ ell (y j)=lsrc (y j):=by
    filter_upwards [geom,raw] with j g0 j0
    exact physical_positive_original_square_recovers_the_Killing_lapse C ψ τ phase unit (y j) _ g0.2.2.1 j0.square.eq_of_nhds
  let r₀:=max O.cutRadius 0+1
  have rr:O.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rpos:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have corr:= (actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime H τ O mp r₀ rr rpos y far).1
  have ratio:Tendsto (fun j=>ell (y j)/‖y j‖) f (𝓝 μ⁻¹):=by
    apply corr.congr'
    filter_upwards [id] with j hj
    change lsrc (y j)/‖y j‖ = ell (y j)/‖y j‖
    rw [hj.2]
  have cal:=positive_mass_conformal_limit_gives_the_full_original_metric_window
    (fun j=>‖y j‖) (fun j=>ell (y j)) (fun j=>g (y j)) μ mp far ratio conf
  obtain ⟨R₂,_,K,_,prices⟩:=actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly H τ O mp phase unit
  obtain ⟨R₃,_,_,_,diff⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ O
  let B:=max 2 (max K A)
  have two:2≤B:=le_max_left _ _
  have kB:K≤B:=(le_max_left _ _).trans (le_max_right _ _)
  have aB:A≤B:=(le_max_right _ _).trans (le_max_right _ _)
  have scaled:Tendsto (fun j=>‖μ⁻¹ • y j‖) f atTop:=by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [far.eventually_ge_atTop (t*μ)] with j h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),inv_mul_eq_div,le_div_iff₀ mp];exact h
  have all:∀ᶠj in f,PhysicalPotGradOriginalRows g TV ZV Er Φ β ell (S j) (e j) (X j) (y j) B μ:=by
    filter_upwards [raw,geom,id,cal,scaled.eventually_gt_atTop R₂,far.eventually_gt_atTop R₃] with j j0 g0 i0 hcal sfar ofar
    obtain ⟨ed,fd,_⟩:=diff (y j) ofar
    apply physical_original_rim_uses_its_own_ADM_estimates _ _ _ _ _ β _ _ _ _ _ A B K μ kB aB two j0 g0.1 g0.2.1
    · have eqnorm : ‖μ⁻¹ • y j‖=‖y j‖/μ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (show 0<μ from mp)),inv_mul_eq_div]
      simpa only [eqnorm] using hcal
    · exact prices _ sfar
    · exact g0.2.2.2
    · exact ed
    · exact fd.const_mul phase
    · exact i0.1
  exact physical_potgrad_at_arbitrary_ADM_mass_gives_the_two_paper_scalar_flux_limits
    g TV ZV Er Φ β ell S e X y B μ (by linarith) mp far all v w ν v0 w0 nrm

#print axioms physical_original_H_ADM_and_the_paper_signed_graph_pay_both_scalar_rim_limits
end
end EMClassification.Tod3.C30RSeatFlux
