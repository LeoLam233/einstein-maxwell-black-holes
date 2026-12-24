import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2
import C30RTod5TheActualOriginalLocalChartOwnsBothPositiveEnergyAndZerothOrderDriftColumnsOfItsSameTrialScalarR3
import C30RTod5ThePaidPhysicalL2EnergyAndUnweightedReadOfTheSameTrialControlBothActualRellichDerivativesR2
import C30RTod5TheActualCompactAngularCutoffAndSameTrialHaveOneGenuineSmoothZeroExtensionInTheirNativePhysicalSquare

namespace EMClassification.Tod4
open Set Function MeasureTheory Topology Filter
open scoped ENNReal Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "ν" => actualNHScreenSquareMeasure 0 0

variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- A single member of the actual finite measured partition supplies
its Hilbert columns and its compactness estimates from the same smooth
cutoff and same positive inverse screen. Values and first derivatives
remain those of the original scalar in that very same square. -/
theorem c30rTod5_one_finite_native_trial_square_supplies_the_exact_physical_Hilbert_columns_and_localized_derivative_bound
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)[IsFiniteMeasure μ]
    (i:Y)(S:C30RTod5MeasuredTrialSquare B μ i)
    (χ:Y→ℝ)(χS:ContMDiff I₂ I₁ ∞ χ)(χC:HasCompactSupport χ)
    (χO:tsupport χ⊆S.e.source)
    (χI:∀y,χ y∈Icc (0:ℝ) 1)
    (density:ContinuousOn S.density S.e.target)
    (a b c h k:Ω→ℝ)
    (ac:ContinuousOn a S.e.target)(bc:ContinuousOn b S.e.target)(cc:ContinuousOn c S.e.target)
    (hc:ContinuousOn h S.e.target)(kc:ContinuousOn k S.e.target)
    (pos:∀z∈S.e.target,∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair (a z) (b z) (c z) v v) :
    let E:=c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)
    let A₀:=c30rTod5ActualMeasuredAngularTrialMap μ
    let du:=fun (u:E) (z:Ω)=>(fderiv ℝ (u.val∘S.e.symm) z (1,0),fderiv ℝ (u.val∘S.e.symm) z (0,1))
    let drift:=fun (u:E) (z:Ω)=>u.val (S.e.symm z) • (h z,k z)
    ∃ (G₁ G₂ K₁ K₂:E→ₗ[ℝ]Lp ℝ 2 ν) (C₁ C₂ A D:ℝ) (f:E→Ω→ℝ),
      0≤C₁ ∧ 0≤C₂ ∧ 0≤A ∧ 0≤D ∧
      (∀u:E,ContDiff ℝ ∞ (f u) ∧
        (∀z∈S.e.target,f u z=χ (S.e.symm z)*u.val (S.e.symm z))) ∧
      (∀u:E,‖K₁ u‖≤C₁*‖A₀ u‖ ∧ ‖K₂ u‖≤C₂*‖A₀ u‖) ∧
      (∀u:E,(∀y,u.val y=1)→G₁ u=0∧G₂ u=0) ∧
      (∀u:E,(∫ z,(fderiv ℝ (f u) z (1,0))^2 ∂ν)+(∫ z,(fderiv ℝ (f u) z (0,1))^2 ∂ν)≤
        A*(‖G₁ u‖^2+‖G₂ u‖^2)+D*‖A₀ u‖^2) ∧
      ∀u v:E,
        let Euv:=fun z=>χ (S.e.symm z)*S.density z*(
           c30rTod5ActualScreenDualPair (a z) (b z) (c z) (du u z) (du v z)+
           c30rTod5ActualScreenDualPair (a z) (b z) (c z) (drift u z) (du v z))
        Integrable Euv ν ∧ inner ℝ (G₁ u+K₁ u) (G₁ v)+inner ℝ (G₂ u+K₂ u) (G₂ v)=∫ z,Euv z ∂ν := by
  classical
  intro E A₀ du drift
  let e:=S.e
  let J:=actualNHScreenSquare 0 0
  let K:=Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1
  have jk:J⊆K:=by
    intro z h
    exact ⟨⟨h.1.1.le,by simpa using h.1.2⟩,⟨h.2.1.le,by simpa using h.2.2⟩⟩
  have Kc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  letI : IsFiniteMeasure ν := ⟨by
    change (((volume:Measure ℝ).prod volume).restrict J) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono jk).trans_lt Kc.measure_lt_top⟩
  have aeJ:∀ᵐ z ∂ν,z∈J:=ae_restrict_mem (actualNH_screen_square_measurable 0 0)
  have aeK:∀ᵐ z ∂ν,z∈K:=aeJ.mono (fun _ h=>jk h)
  have aeE:∀ᵐ z ∂ν,z∈e.target:=aeK.mono (fun _ h=>S.box h)
  have bRead:S.back=ᵐ[ν] (e.symm:Ω→Y):=aeE.mono (fun z h=>S.bRead z h)
  have bp:Measure.QuasiMeasurePreserving S.back ν μ:=
    ⟨S.bm,S.bPreserve.absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
  have actual(u:E):(A₀ u:Y→ℝ)=ᵐ[μ] u.val :=
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ u.val
  obtain ⟨ξ,ξS,ξSub,ξRead,ξD,_⟩:=
    c30rTod5_the_original_compact_partition_piece_has_a_smooth_zero_extension_with_the_true_first_native_product_jets
      e S.inverse χ (fun _=>1) χS contMDiff_const χC χO
  have img:IsCompact (e '' tsupport χ):=χC.image_of_continuousOn (e.continuousOn.mono χO)
  have ξc:HasCompactSupport ξ:=img.of_isClosed_subset isClosed_closure ξSub
  have ξO:tsupport ξ⊆e.target:=by
    intro z Z
    rcases ξSub Z with ⟨y,hY,hyz⟩
    exact hyz ▸ e.map_source (χO hY)
  have ξeq(z:Ω)(Z:z∈e.target):ξ z=χ (e.symm z):=by simpa only [mul_one] using ξRead z Z
  have dfχ(z:Ω)(Z:z∈e.target)(v:Ω):fderiv ℝ ξ z v=fderiv ℝ (χ∘e.symm) z v:=by
    have h:HasFDerivAt ((fun _ :Y=>(1:ℝ))∘(e.symm:Ω→Y)) 0 z:=hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z
    rw [ξD z Z v,h.fderiv,ContinuousLinearMap.zero_apply,mul_zero,zero_add,one_mul]
  have ξlim:∀ᵐ z ∂ν,ξ z∈Icc (0:ℝ) 1:=aeE.mono (fun z h=>(ξeq z h).symm ▸ χI (e.symm z))
  have piv(z:Ω)(Z:z∈e.target):0<a z∧0<c z-(b z)^2/a z:=
    c30rTod5_positive_actual_screen_quadratic_pays_both_native_positive_pivots (a z) (b z) (c z) (pos z Z)
  obtain ⟨G₁,G₂,K₁,K₂,C₁,C₂,C₁p,C₂p,g₁,g₂,k₁,k₂,kn,kz⟩:=
    c30rTod5_one_original_angular_chart_and_its_weighted_measured_reader_pay_two_exact_gradient_and_drift_L2_columns
      e S.inverse μ ν S.back bp bRead S.localize S.localRead ξ S.density a b c h k ξS.continuous ξc ξO
      density ac bc cc hc kc piv A₀ actual
  have Kn:K.Nonempty:=⟨(0,0),by norm_num [K]⟩
  obtain ⟨lo,lK,low⟩:=Kc.exists_isMinOn Kn S.densityCont
  obtain ⟨hi,hK,high⟩:=Kc.exists_isMaxOn Kn S.densityCont
  let δ:=S.density lo
  let C:=S.density hi
  have δp:0<δ:=S.densityPos lo lK
  have Cp:0<C:=S.densityPos hi hK
  have density_bounds:∀ᵐ z ∂ν,δ≤S.density z∧S.density z≤C:=aeK.mono
    (fun z h=>⟨low h,high h⟩)
  have ρm:AEStronglyMeasurable S.density ν:=by
    have h:(K.indicator S.density)=ᵐ[ν] S.density:=aeK.mono (fun x h=>indicator_of_mem h _)
    have m:Measurable (K.indicator S.density):=by
      letI : DecidablePred (·∈K) := Classical.decPred _
      have Pm:Measurable (K.piecewise S.density (fun _ : Ω=>(0:ℝ))):=
        S.densityCont.measurable_piecewise continuousOn_const Kc.isClosed.measurableSet
      have t:K.indicator S.density=K.piecewise S.density (fun _ : Ω=>(0:ℝ)):=by
        funext z
        by_cases hs:z∈K
        · rw [indicator_of_mem hs,piecewise_eq_of_mem _ _ _ hs]
        · rw [indicator_of_notMem hs,piecewise_eq_of_notMem _ _ _ hs]
      rwa [t]
    exact m.aestronglyMeasurable.congr h
  obtain ⟨l,lp,ell⟩:=c30rTod5_one_compact_original_angular_screen_has_a_single_strict_ellipticity_constant_for_its_written_dual_metric
    K Kc Kn a b c (ac.mono S.box) (bc.mono S.box) (cc.mono S.box) (fun z h=>pos z (S.box h))
  let dx:=fun z:Ω=>fderiv ℝ ξ z (1,0)
  let dy:=fun z:Ω=>fderiv ℝ ξ z (0,1)
  have xx:Continuous dx:=((ξS.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have yy:Continuous dy:=((ξS.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨X,xbd⟩:=Kc.exists_bound_of_continuousOn (xx.continuousOn : ContinuousOn dx K)
  obtain ⟨Y',ybd⟩:=Kc.exists_bound_of_continuousOn (yy.continuousOn : ContinuousOn dy K)
  let P:=max 0 (max X Y')
  have Pp:0≤P:=le_max_left _ _
  have prices:∀ᵐ z ∂ν,ξ z∈Icc (0:ℝ) 1∧|dx z|≤P∧|dy z|≤P:=by
    filter_upwards [aeK,ξlim] with z h ξh
    exact ⟨ξh,(show |dx z|≤X by simpa only [Real.norm_eq_abs] using xbd z h).trans
       ((le_max_left _ _).trans (le_max_right _ _)),
       (show |dy z|≤Y' by simpa only [Real.norm_eq_abs] using ybd z h).trans
       ((le_max_right _ _).trans (le_max_right _ _))⟩
  have line(u:E):∃ f:Ω→ℝ,ContDiff ℝ ∞ f∧HasCompactSupport f∧
      (∀z∈e.target,f z=χ (e.symm z)*u.val (e.symm z))∧
      (∀z∈e.target,∀v:Ω,fderiv ℝ f z v=
        χ (e.symm z)*fderiv ℝ (u.val∘e.symm) z v+u.val (e.symm z)*fderiv ℝ (χ∘e.symm) z v) :=by
    obtain ⟨f,S,sub,rd,d,_⟩:=c30rTod5_the_original_compact_partition_piece_has_a_smooth_zero_extension_with_the_true_first_native_product_jets
      e S.inverse χ u.val χS u.property χC χO
    exact ⟨f,S,img.of_isClosed_subset isClosed_closure sub,rd,d⟩
  choose f fS fk fv fd using line
  let rel := 2/(δ*l)
  let co := (4*P^2/δ)*C*‖S.localize‖^2
  refine ⟨G₁,G₂,K₁,K₂,C₁,C₂,rel,co,f,C₁p,C₂p,by positivity,by positivity,
    fun u=>⟨fS u,fv u⟩,kn,kz,?_,?_⟩
  · intro u
    let a₀:=A₀ u
    let U:=S.localize a₀
    let g:=fun z=>u.val (e.symm z)
    have lr:(U:Ω→ℝ)=ᵐ[ν] g:=
      (S.localRead a₀).trans ((bp.ae_eq_comp (actual u)).trans (bRead.mono (fun z e=>congrArg u.val e)))
    have bound:‖U‖≤‖S.localize‖*‖A₀ u‖:=S.localize.le_opNorm a₀
    have en:∀ᵐ z ∂ν,l*((du u z).1^2+(du u z).2^2)≤
        c30rTod5ActualScreenDualPair (a z) (b z) (c z) (du u z) (du u z):=
      aeK.mono (fun z h=>ell z h (du u z))
    have prod:∀ᵐ z ∂ν,
        fderiv ℝ (f u) z (1,0)=ξ z*(du u z).1+g z*dx z ∧
        fderiv ℝ (f u) z (0,1)=ξ z*(du u z).2+g z*dy z:=by
      filter_upwards [aeE] with z Z
      exact ⟨by rw [fd u z Z (1,0),ξeq z Z,←dfχ z Z (1,0)] <;> rfl,
        by rw [fd u z Z (0,1),ξeq z Z,←dfχ z Z (0,1)] <;> rfl⟩
    have derivative := c30rTod5_the_two_native_Rellich_derivatives_are_bounded_by_the_same_original_L2_and_weighted_Einstein_Maxwell_screen_energy
      ν g (fun z=>(du u z).1) (fun z=>(du u z).2) ξ dx dy S.density a b c (f u) U (G₁ u) (G₂ u)
      lr (fS u) (fk u) δ l P C δp lp Pp Cp.le ρm density_bounds en
      (aeE.mono (fun z Z=>⟨(piv z Z).1,(piv z Z).2.le⟩)) prices prod (g₁ u) (g₂ u)
    refine derivative.trans ?_
    have powBound:‖U‖^2≤(‖S.localize‖*‖A₀ u‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) bound _
    have coef:0≤4*P^2/δ:=by positivity
    dsimp only [rel,co]
    calc
      _≤(2/(δ*l))*(‖G₁ u‖^2+‖G₂ u‖^2)+(4*P^2/δ)*(C*(‖S.localize‖*‖A₀ u‖)^2):=by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left powBound Cp.le) coef)
      _=_:=by ring
  · intro u v
    have w:∀ᵐ z ∂ν,0≤ξ z*S.density z:=
      (ξlim.and density_bounds).mono (fun _ b=>mul_nonneg b.1.1 (δp.le.trans b.2.1))
    have pair:=c30rTod5_the_actual_two_L2_column_pairings_are_exactly_the_original_measured_screen_bilinear_integral
      ν a b c S.density ξ (du u) (drift u) (du v)
      (aeE.mono (fun z h=>⟨(piv z h).1,(piv z h).2.le⟩)) w
      (G₁ u) (G₂ u) (K₁ u) (K₂ u) (G₁ v) (G₂ v) (g₁ u) (g₂ u) (k₁ u) (k₂ u) (g₁ v) (g₂ v)
    have congr: (fun z=>ξ z*S.density z*(c30rTod5ActualScreenDualPair (a z) (b z) (c z) (du u z) (du v z)+
          c30rTod5ActualScreenDualPair (a z) (b z) (c z) (drift u z) (du v z)))=ᵐ[ν]
      (fun z=>χ (e.symm z)*S.density z*(c30rTod5ActualScreenDualPair (a z) (b z) (c z) (du u z) (du v z)+
          c30rTod5ActualScreenDualPair (a z) (b z) (c z) (drift u z) (du v z))):=
      aeE.mono (fun z Z=>by dsimp only; rw [ξeq z Z])
    exact ⟨pair.1.congr congr,pair.2.trans (integral_congr_ae congr)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_finite_native_trial_square_supplies_the_exact_physical_Hilbert_columns_and_localized_derivative_bound