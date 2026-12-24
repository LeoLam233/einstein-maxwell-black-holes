import C30RSeatSpin.OriginalPhysicalTheFixedOuterComparisonRoomPaysOneTrueKillingObserverBoundThroughTheZeroSharpParameterR2
import C30RSeatHorizontalCompactLapse
import C30RSeatHorizontalPhysicalFrame
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- Invariant form of the clock read for any tangent event, not just the centre of an adapted chart. -/
theorem c30rTod6_the_original_sharp_stationary_time_square_is_exactly_its_cube_root_Ernst_factor_times_the_unchanged_original_norm_over_the_positive_clock_denominator
    (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:M)(ff:c30rOriginalF H x<1):
    let f:=c30rOriginalF H x
    let q:=sharpQ (c30rSourceLambda s) f
    let L:=c30rGlobalL Q s x;
    -(c30rGlobalSharpTensor Q s x (H.T x) (H.T x))=L^(1/3:ℝ)*f/q:=by
  intro f q L
  obtain ⟨l₀,l₁⟩:=c30rLambda_price s hs
  have qp:0<q:=(sharp_parameters_positive _ _ l₀ l₁ ff).1
  have endpoints:=c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x ff
  have D:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 x endpoints
  have dp:0<actualPhysicalD H Q.a Q.b Q.ψ s x:=(sq_pos_of_pos D.1).trans_le D.2.2.1
  have lp:0<L:=div_pos dp qp
  have read:L*q=actualPhysicalD H Q.a Q.b Q.ψ s x:=div_mul_cancel₀ _ qp.ne'
  have pw:L^(-(2/3):ℝ)*L=L^(1/3:ℝ):=by
    calc
      _=L^(-(2/3):ℝ)*L^(1:ℝ):=by rw [Real.rpow_one]
      _=L^(1/3:ℝ):=by rw [←Real.rpow_add lp];norm_num
  rw [c30rTod5_the_real_sharp_Killing_square_is_the_same_original_positive_radial_weight Q s hs x ff]
  change (L^(-(2/3):ℝ)*actualPhysicalD H Q.a Q.b Q.ψ s x)*f/q^2=L^(1/3:ℝ)*f/q
  rw [←read,←pw]
  field_simp [qp.ne'] <;> ring

/-- The spatial compact K can be an entire true harmonic sphere. We first fix K, not one chart nor any time bound for the graph. The geometric contact law supplies the numerator and the compact original Ernst data give the denominator, uniformly for all normalized sections at arbitrary heights. -/
theorem c30rTod6_the_actual_compact_outer_orbit_sphere_itself_pays_a_common_unit_Killing_observer_angle_for_every_original_contact_controlled_graph_down_to_the_zero_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (K:Set (C30RBase H))(KC:IsCompact K)(strict:∀p∈K,0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1):
    ∃β>0,∃C>0,∀p∈K,∀s∈Icc (0:ℝ) (1/2),∀u:C30RBase H→ℝ,
      let w:=c30rNativeHeight H u p
      let y:=c30rModelCenter H p
      let z:=c30rHeightPoint w y
      let G:=c30rGSharpFromOriginal N Q p s
      let h:=c30rHeightSlope w
      let P:=stationaryGraphPressure G h z
      let L:=c30rSourceL N Q p s z
      let x:=c30rSourceRoom N p z
      let B:=c30rGlobalSharpTensor Q s x
      let T:=H.T x
      let ν:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G h z)
      let W:=(Real.sqrt (-(B T T)))⁻¹ • T
      β≤-(B T T) ∧ (DifferentiableAt ℝ w y→0<P→c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L→
        B ν ν= -1 ∧ (∀v:SpaceModel,B ν (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p w) y v)=0) ∧
        0< -(B ν W) ∧ -(B ν W)≤C):=by
  have fmin:∃ f₀>0,∀p∈K,f₀≤c30rOldKillingNormAtBase N p:=by
    by_cases ne:K.Nonempty
    · obtain ⟨p,hp,minimum⟩:=KC.exists_isMinOn ne (c30rOldKillingScalarContinuous N Q).continuousOn
      exact ⟨_,(strict p hp).1,fun _ hq=>minimum hq⟩
    · exact ⟨1,one_pos,fun p hp=>(ne ⟨p,hp⟩).elim⟩
  obtain ⟨f₀,fpos,low⟩:=fmin
  obtain ⟨ε,εp,firm⟩:=c30rTrueCompactSharpFactorFloor N Q K KC (fun p hp=>(strict p hp).2)
  obtain ⟨c,cp,norms⟩:=c30rTrueSharpCompactHalfBandLapse N Q K KC (fun p hp=>(strict p hp).2)
  let β:=ε^(1/3:ℝ)*f₀
  have βp:0<β:=mul_pos (Real.rpow_pos_of_pos εp _) fpos
  refine ⟨β,βp,(Real.sqrt c)⁻¹/(Real.sqrt β),div_pos (inv_pos.mpr (Real.sqrt_pos.mpr cp)) (Real.sqrt_pos.mpr βp),?_⟩
  intro p pk s hs u w y z G h P L x B T ν W
  have ss:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.trans (by norm_num)⟩
  obtain ⟨inside,orig⟩:=c30rGenuineHeightReadsOldNorm N p w
  change c30rOriginalF H x=c30rOldKillingNormAtBase N p at orig
  have ff:c30rOriginalF H x<1:=orig.symm ▸ (strict p pk).2
  have f0:f₀≤c30rOriginalF H x:=orig.symm ▸ low p pk
  have l0:ε≤c30rGlobalL Q s x:=firm p pk s ss u
  let q:=sharpQ (c30rSourceLambda s) (c30rOriginalF H x)
  obtain ⟨la,lb⟩:=c30rLambda_price s ss
  have qp:0<q:=(sharp_parameters_positive _ _ la lb ff).1
  have q1:q≤1:=sub_le_self _ (mul_nonneg la (fpos.le.trans f0))
  have ll:ε^(1/3:ℝ)≤(c30rGlobalL Q s x)^(1/3:ℝ):=Real.rpow_le_rpow εp.le l0 (by norm_num)
  have bg:β≤ -(B T T):=by
    change β ≤ -(c30rGlobalSharpTensor Q s x (H.T x) (H.T x))
    rw [c30rTod6_the_original_sharp_stationary_time_square_is_exactly_its_cube_root_Ernst_factor_times_the_unchanged_original_norm_over_the_positive_clock_denominator Q s ss x ff]
    apply (le_div_iff₀ qp).mpr
    exact (mul_le_of_le_one_right βp.le q1).trans (mul_le_mul ll f0 fpos.le ((Real.rpow_nonneg εp.le _).trans ll))
  refine ⟨bg,?_⟩
  intro wd pp contact
  obtain ⟨P0,_,_⟩:=norms p pk s hs u pp contact
  obtain ⟨unit,ortho,lap⟩:=c30rTrueStationaryGraphUnitNormal N Q p s w y wd inside pp
  change -B ν T=(Real.sqrt P)⁻¹ at lap
  have angle: -(B ν W)=(Real.sqrt P)⁻¹/(Real.sqrt (-(B T T))):=by
    change -(B ν ((Real.sqrt (-(B T T)))⁻¹ • T))=_
    rw [map_smul,smul_eq_mul,←mul_neg,lap,div_eq_inv_mul]
  have sq_pos:0<Real.sqrt (-(B T T)):=Real.sqrt_pos.mpr (βp.trans_le bg)
  have bound: (Real.sqrt P)⁻¹≤(Real.sqrt c)⁻¹:=inv_anti₀ (Real.sqrt_pos.mpr cp) (Real.sqrt_le_sqrt P0)
  exact ⟨unit,ortho,angle.symm ▸ div_pos (inv_pos.mpr (Real.sqrt_pos.mpr pp)) sq_pos,
    angle.trans_le ((div_le_div_of_nonneg_right bound sq_pos.le).trans
      (div_le_div_of_nonneg_left (inv_pos.mpr (Real.sqrt_pos.mpr cp)).le (Real.sqrt_pos.mpr βp) (Real.sqrt_le_sqrt bg)))⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_sharp_stationary_time_square_is_exactly_its_cube_root_Ernst_factor_times_the_unchanged_original_norm_over_the_positive_clock_denominator
#print axioms EMClassification.Tod4.c30rTod6_the_actual_compact_outer_orbit_sphere_itself_pays_a_common_unit_Killing_observer_angle_for_every_original_contact_controlled_graph_down_to_the_zero_parameter
