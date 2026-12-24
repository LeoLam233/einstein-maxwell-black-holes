import C30RSeatSpin.OriginalADMSeed

/-! Mass calibration of the constructed positive global amplitude, with no
unit-mass normalization. The same true ADM coefficient that keeps the Ernst
denominator away from zero selects the nonzero asymptotic growth of the
normalized source on the original labelled end. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section

private theorem monopole_ratio (Er Φ:ℝ→ℂ) (μ:ℝ) (mp:0<μ) (β:ℂ)
    (he:Tendsto (fun r:ℝ=>(r:ℂ)*(Er r-1)) atTop (𝓝 (-2*(μ:ℂ))))
    (hp:Tendsto (fun r:ℝ=>(r:ℂ)*Φ r) atTop (𝓝 β)) :
    let u:=fun r=>(1-Er r)/2
    let f:=fun r=>(Er r).re+Complex.normSq (Φ r)
    Tendsto (fun r=>Real.sqrt (f r/Complex.normSq (u r))/r) atTop (𝓝 μ⁻¹) := by
  intro u f
  have nz:∀ᶠr:ℝ in atTop,0<r:=eventually_gt_atTop _
  have inv:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,map_zero,Complex.ofReal_zero] using
      (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  have decay (Y:ℝ→ℂ) (b:ℂ) (h:Tendsto (fun r:ℝ=>(r:ℂ)*Y r) atTop (𝓝 b)) :
      Tendsto Y atTop (𝓝 0) := by
    have z:=inv.mul h
    rw [zero_mul] at z
    apply z.congr'
    filter_upwards [nz] with r rp
    change (((r⁻¹:ℝ):ℂ))*((r:ℂ)*Y r)=Y r
    rw [Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr rp.ne'),one_mul]
  have er:Tendsto Er atTop (𝓝 1) := by
    simpa [Pi.add_apply] using (decay (fun r=>Er r-1) _ he).add_const (1:ℂ)
  have ph:=decay Φ β hp
  have fl:Tendsto f atTop (𝓝 1) := by
    have z:=(Complex.continuous_re.continuousAt.tendsto.comp er).add
      (Complex.continuous_normSq.continuousAt.tendsto.comp ph)
    simpa only [f,Function.comp_def,Complex.one_re,map_zero,add_zero] using z
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*u r) atTop (𝓝 (μ:ℂ)) := by
    have z:=he.div_const (-2:ℂ)
    rw [show -2*(μ:ℂ)/(-2:ℂ)=(μ:ℂ) by ring] at z
    apply z.congr
    intro r
    change (r:ℂ)*(Er r-1)/(-2)=(r:ℂ)*((1-Er r)/2)
    ring
  have q:Tendsto (fun r=>Real.sqrt (f r)/‖(r:ℂ)*u r‖) atTop (𝓝 ((Real.sqrt 1)/‖(μ:ℂ)‖)) :=
    fl.sqrt.div ru.norm (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr mp.ne'))
  have q' : Tendsto (fun r=>Real.sqrt (f r)/‖(r:ℂ)*u r‖) atTop (𝓝 μ⁻¹) := by
    simpa only [Real.sqrt_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp,one_div] using q
  apply q'.congr'
  filter_upwards [nz,fl.eventually_const_le zero_lt_one] with r rp fp
  change Real.sqrt (f r)/‖(r:ℂ)*u r‖ = Real.sqrt (f r/Complex.normSq (u r))/r
  rw [Real.sqrt_div fp,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,div_div,mul_comm r]

variable {P S:Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

theorem original_measured_lapse_calibration (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ)
    (O:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<O.sameADMMass)
    {Z:Type*} {l:Filter Z} (y:Z→SpaceModel) (far:Tendsto (fun z=>‖y z‖) l atTop) :
    Tendsto (fun z=>trueOuterErnstLapse H τ O (y z)/‖y z‖) l (𝓝 O.sameADMMass⁻¹) := by
  let C:=O.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
  let w:=restTimeWrittenSlice τ
  let s:=max O.cutRadius 0 + 1
  have sc:O.cutRadius<s:=(le_max_left _ _).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right _ _).trans_lt (lt_add_one _)
  apply actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres
      (trueOuterErnstLapse H τ O) O.sameADMMass⁻¹ _ y far
  intro z rad
  obtain ⟨he,hp⟩:=rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ O s sc sp z rad
  have m:=monopole_ratio (fun r=>C.ernst ψ (w (z r))) (fun r=>C.complexPotential (w (z r))) _ mp _ he hp
  apply m.congr
  intro r
  let q:=w (z r)
  have real : (C.ernst ψ q).re+Complex.normSq (C.complexPotential q) = -C.metric q 0 0 := by
    simp only [RestActualStationaryChart.ernst,RestActualStationaryChart.complexPotential,
      Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.add_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  change Real.sqrt (((C.ernst ψ q).re+Complex.normSq (C.complexPotential q))/_) / r = _
  rw [real]
  rfl

variable {Y I:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y]

theorem original_adm_seed_with_calibrated_nonzero_growth
    (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) (D:ActualSpinEndHeightCover Y I)
    (A:ActualSpatialMetricAtlas Y) (i:I) (p:Y)
    (tail:D.tail i⊆(A.chart p).source)
    (chart:ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (b:ℝ) (rad:∀x∈D.tail i,b<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x)) :
    ∃(L:Y→ℝ)(R:ℝ), b<R ∧ 2<R ∧ ContMDiff CutModel RModel ∞ L ∧ (∀x,0<L x) ∧
      (∀x∈D.tail i,R<D.depth i x → L=ᶠ[𝓝 x](trueOuterErnstLapse H τ O ∘ A.chart p)) ∧
      (∀x∉D.tail i,L=ᶠ[𝓝 x](fun _=>1)) ∧
      Tendsto (fun x=>L x/‖A.chart p x‖) (D.markedEndFilter i) (𝓝 O.sameADMMass⁻¹) ∧
      Tendsto (fun x=>O.sameADMMass*L x*Real.exp (-D.depth i x)) (D.markedEndFilter i) (𝓝 1) := by
  obtain ⟨L,R,bR,two,sm,pos,same,off⟩:=original_adm_positive_seed_amplitude H τ O mp D A i p tail chart b rad
  have deep (v:ℝ): ∀ᶠx in D.markedEndFilter i,x∈D.tail i ∧ v<D.depth i x :=
    (D.eventually_on_same_marked_end i _).2 ⟨v+1,fun x hx h=>⟨hx,(lt_add_one _).trans_le h⟩⟩
  have far:Tendsto (fun x=>‖A.chart p x‖) (D.markedEndFilter i) atTop := by
    apply tendsto_atTop.mpr
    intro s
    filter_upwards [deep (max s b)] with x hx
    have ds: s<D.depth i x:=(le_max_left _ _).trans_lt hx.2
    rw [rad x hx.1 ((le_max_right _ _).trans_lt hx.2)]
    linarith only [ds,Real.add_one_le_exp (D.depth i x)]
  have rat:=original_measured_lapse_calibration H τ O mp (A.chart p) far
  have raw:Tendsto (fun x=>L x/‖A.chart p x‖) (D.markedEndFilter i) (𝓝 O.sameADMMass⁻¹) := by
    apply rat.congr'
    filter_upwards [deep R] with x hx
    rw [(same x hx.1 hx.2).eq_of_nhds]
    rfl
  refine ⟨L,R,bR,two,sm,pos,same,off,raw,?_⟩
  have unit:=raw.const_mul O.sameADMMass
  rw [mul_inv_cancel₀ mp.ne'] at unit
  apply unit.congr'
  filter_upwards [deep b] with x hx
  change O.sameADMMass*(L x/‖A.chart p x‖)=O.sameADMMass*L x*Real.exp (-D.depth i x)
  rw [rad x hx.1 hx.2,Real.exp_neg,div_eq_mul_inv,mul_assoc]

#print axioms original_adm_seed_with_calibrated_nonzero_growth
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin