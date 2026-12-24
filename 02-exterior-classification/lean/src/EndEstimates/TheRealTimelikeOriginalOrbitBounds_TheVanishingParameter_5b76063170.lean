import C30RTod6OnEveryTrueCompactTimelikeOuterSphereAllContactControlledSharpGraphsBoundTheirOwnNormalizedKillingObserverEvenAsTheParameterAndAnyHeightVaryToZero
import C30RTod5ActualOriginalSharpOpenRoomHasEveryWrittenLorentzColumn
import C30RTod5TheActualSharpsOwnOrientedClockGivesThePositiveIntrinsicComparisonAngleR4
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem tod6_original_normalized_time_axis_pays_every_actual_clock_angle
    (G : Cov2) (z n : SpaceTimeModel) (θ : SpaceTimeModel→ℝ)
    (S : (G z).transpose=G z) (D : IsUnit (G z).det)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (lor : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (U : chartB G z n n= -1)
    (β p L : ℝ) (β₀ : 0<β) (p₀ : 0<p) (L₀ : 0≤L)
    (B : β≤ -chartB G z (eAxis 0) (eAxis 0))
    (P : p≤graphActualClockSquare G θ z) (θt : fderiv ℝ θ z (eAxis 0)=1)
    (K : let W:=(Real.sqrt (-chartB G z (eAxis 0) (eAxis 0)))⁻¹ • eAxis 0;
      -chartB G z n W∈Ioc 0 L) :
    -chartB G z n (graphActualTemporalObserver G θ z)∈
      Icc 1 (2*L*((Real.sqrt p)⁻¹*(Real.sqrt β)⁻¹)) := by
  let g := chartB G z
  let T := eAxis 0
  let P₁ := graphActualClockSquare G θ z
  let V := graphActualTemporalObserver G θ z
  let r := Real.sqrt (-g T T)
  let W : SpaceTimeModel := r⁻¹ • T
  have qp : 0<P₁ := p₀.trans_le P
  have rp : 0<r := Real.sqrt_pos.mpr (β₀.trans_le B)
  have βs : 0<Real.sqrt β := Real.sqrt_pos.mpr β₀
  have ps : 0<Real.sqrt p := Real.sqrt_pos.mpr p₀
  have sym (a b : SpaceTimeModel) : g a b=g b a :=
    c30rLead14_written_symm_of_same_matrix G z a b
      (fun i k=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i k) S).symm)
  have rsq : r^2= -g T T := Real.sq_sqrt (β₀.le.trans B)
  have WU : g W W= -1 := by
    simp only [W,map_smul,_root_.smul_apply,smul_eq_mul]
    rw [show g T T= -(r^2) by linarith only [rsq]]
    field_simp [rp.ne']
  have VU : g V V= -1 := actualGraph_temporalObserver_unit G θ z D qp
  have I : r⁻¹≤(Real.sqrt β)⁻¹ := (inv_le_inv₀ rp βs).mpr (Real.sqrt_le_sqrt B)
  have PD : (Real.sqrt P₁)⁻¹≤(Real.sqrt p)⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr qp) ps).mpr (Real.sqrt_le_sqrt P)
  have vT : -g V T=(Real.sqrt P₁)⁻¹ := by
    rw [sym V T]
    have j := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z T D
    change g T V= -P₁^(-(1/2):ℝ)*fderiv ℝ θ z T at j
    rw [j,show fderiv ℝ θ z T=1 from θt,mul_one,neg_neg,Real.rpow_neg qp.le,←Real.sqrt_eq_rpow]
  have vW : -g V W = (Real.sqrt P₁)⁻¹*r⁻¹ := by
    simp only [W,map_smul,smul_eq_mul]
    rw [←vT]
    ring
  have npos : 0< -g n W := K.1
  have vpos : 0< -g V W := by rw [vW]; exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr qp)) (inv_pos.mpr rp)
  have vb : -g V W≤(Real.sqrt p)⁻¹*(Real.sqrt β)⁻¹ := by
    rw [vW]
    exact mul_le_mul PD I (inv_nonneg.mpr rp.le) (inv_nonneg.mpr ps.le)
  obtain ⟨low,hi⟩ :=
    c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W V S J lor U WU VU npos vpos
  refine ⟨low,hi.trans ?_⟩
  change 2*(-g n W)*(-g V W)≤_
  exact mul_le_mul (mul_le_mul_of_nonneg_left K.2 (by norm_num)) vb vpos.le (mul_nonneg (by norm_num) L₀)

/-- On the part of the *true* original orbit space where its own Killing vector is timelike, no comparison-family compact filling, no separately controlled reference observer, and no upper bound on the graph heights is needed to transfer the actual positive graph angles down to s=0. The physical reference time has derivative one on the unchanged Killing field and only its own true positive pressure enters. -/
theorem c30rTod6_on_any_true_timelike_spatial_compact_every_positive_contact_graph_pays_its_actual_comparison_angle_for_any_reference_time_with_a_pressure_floor_all_the_way_to_zero
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (K:Set (C30RBase H))(kc:IsCompact K)(tim:∀p∈K,0<c30rOldKillingNormAtBase N p ∧ c30rOldKillingNormAtBase N p<1):
    ∃β>0,∃m>0,∀p∈K,∀s∈Icc (0:ℝ) (1/2),∀u:C30RBase H→ℝ,
      let w:=c30rNativeHeight H u p
      let y:=c30rModelCenter H p
      let z:=c30rHeightPoint w y
      let G:=c30rGSharpFromOriginal N Q p s
      let slope:=c30rHeightSlope w
      let P:=stationaryGraphPressure G slope z
      let L:=c30rSourceL N Q p s z
      let n:=stationaryGraphNormalCoord G slope z
      DifferentiableAt ℝ w y→0<P→c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L→
      ∀θ:SpaceTimeModel→ℝ,∀a>0,a≤graphActualClockSquare G θ z→fderiv ℝ θ z (eAxis 0)=1→
        -chartB G z n (graphActualTemporalObserver G θ z)∈Icc 1 (2*m*((Real.sqrt a)⁻¹*(Real.sqrt β)⁻¹)):=by
  obtain ⟨β,βp,m,mp,all⟩:=c30rTod6_the_actual_compact_outer_orbit_sphere_itself_pays_a_common_unit_Killing_observer_angle_for_every_original_contact_controlled_graph_down_to_the_zero_parameter N Q K kc tim
  refine ⟨β,βp,m,mp,?_⟩
  intro p pk s hs u w y z G slope P L n dw pp contact θ a ap θp clock
  let x:=c30rSourceRoom N p z
  let J:=mfderiv STModel STModel (c30rSourceRoom N p) z
  let A:=c30rGlobalSharpTensor Q s x
  obtain ⟨inside,orig⟩:=c30rGenuineHeightReadsOldNorm N p w
  have ff:c30rOriginalF H x<1:=orig.symm ▸ (tim p pk).2
  have ss:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.trans (by norm_num)⟩
  obtain ⟨neg,sym,frame,frm⟩:=(c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family N Q p).2.2 (s,z)
    (c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected N Q p z inside s ss (Or.inr ff))
  have pull (b c:SpaceTimeModel):chartB G z b c=A (J b) (J c):=c30rTrueSharpChartAllTangentRead N Q p s z inside b c
  have clk:J (eAxis 0)=H.T x:=c30rSourceClockIsOriginal N p z inside
  have btime:chartB G z (eAxis 0) (eAxis 0)=A (H.T x) (H.T x):=by rw [pull,clk]
  obtain ⟨force,rest⟩:=all p pk s hs u
  obtain ⟨nUnit,_,P₀,P₁⟩:=rest dw pp contact
  have frameRead(b c:SpaceTimeModel):chartB G z b c=graphMinkowskiPair (frame b) (frame c):=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z b c sym).symm.trans (frm b c)
  apply tod6_original_normalized_time_axis_pays_every_actual_clock_angle G z n θ sym (isUnit_iff_ne_zero.mpr neg.ne) frame frameRead
    ((pull n n).trans nUnit) β a m βp ap mp.le (btime.symm ▸ force) θp clock
  change -chartB G z n ((Real.sqrt (-chartB G z (eAxis 0) (eAxis 0)))⁻¹ • eAxis 0)∈Ioc 0 m
  let c : ℝ := (Real.sqrt (-A (H.T x) (H.T x)))⁻¹
  have sc : J (c • (eAxis 0 : TangentSpace STModel z)) = c • H.T x :=
    (J.map_smul c _).trans (congrArg (fun v : TangentSpace STModel x => c • v) clk)
  have read : chartB G z n (c • eAxis 0) = A (J n) (c • H.T x) :=
    (pull n (c • eAxis 0)).trans (congrArg (fun v : TangentSpace STModel x => A (J n) v) sc)
  rw [btime]
  change -chartB G z n (c • eAxis 0) ∈ Ioc 0 m
  rw [read]
  exact ⟨P₀,P₁⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_on_any_true_timelike_spatial_compact_every_positive_contact_graph_pays_its_actual_comparison_angle_for_any_reference_time_with_a_pressure_floor_all_the_way_to_zero
