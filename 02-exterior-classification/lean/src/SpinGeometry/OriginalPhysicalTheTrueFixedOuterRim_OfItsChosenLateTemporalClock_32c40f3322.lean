import C30RTod5TheActualSharpsOwnOrientedClockGivesThePositiveIntrinsicComparisonAngleR4

/-! The fixed exterior rim in §8 has a timelike original Killing leg.
For the one late comparison height the true clock has differential one
on that leg. Two pressure floors and the true Killing square therefore
pay the intrinsic boundary angle without any independently supplied
observer comparison. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

private theorem c30rTod2_same_true_temporal_observer_angle_on_the_fixed_timelike_axis
    (G : Cov2) (z n : SpaceTimeModel) (θ : SpaceTimeModel→ℝ)
    (S : (G z).transpose=G z) (D : IsUnit (G z).det)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (lor : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (U : chartB G z n n= -1)
    (β p L : ℝ) (β₀ : 0<β) (p₀ : 0<p) (L₀ : 0≤L)
    (B : β≤ -chartB G z (eAxis 0) (eAxis 0))
    (P : p≤graphActualClockSquare G θ z) (θt : fderiv ℝ θ z (eAxis 0)=1)
    (A : 0< -chartB G z n (eAxis 0)) (C : -chartB G z n (eAxis 0)≤L) :
    -chartB G z n (graphActualTemporalObserver G θ z)∈
      Icc 1 (2*L/(β*Real.sqrt p)) := by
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
  have nW : -g n W = (-g n T)*r⁻¹ := by simp only [W,map_smul,smul_eq_mul]; ring
  have vT : -g V T=(Real.sqrt P₁)⁻¹ := by
    rw [sym V T]
    have j := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z T D
    change g T V= -P₁^(-(1/2):ℝ)*fderiv ℝ θ z T at j
    rw [j,show fderiv ℝ θ z T=1 from θt,mul_one,neg_neg,Real.rpow_neg qp.le,←Real.sqrt_eq_rpow]
  have vW : -g V W = (Real.sqrt P₁)⁻¹*r⁻¹ := by
    simp only [W,map_smul,smul_eq_mul]
    rw [←vT]
    ring
  have npos : 0< -g n W := by rw [nW]; exact mul_pos A (inv_pos.mpr rp)
  have vpos : 0< -g V W := by rw [vW]; exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr qp)) (inv_pos.mpr rp)
  have nb : -g n W≤L*(Real.sqrt β)⁻¹ := by
    rw [nW]
    exact mul_le_mul C I (inv_nonneg.mpr rp.le) L₀
  have vb : -g V W≤(Real.sqrt p)⁻¹*(Real.sqrt β)⁻¹ := by
    rw [vW]
    exact mul_le_mul PD I (inv_nonneg.mpr rp.le) (inv_nonneg.mpr ps.le)
  obtain ⟨low,hi⟩ :=
    c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W V S J lor U WU VU npos vpos
  refine ⟨low,hi.trans ?_⟩
  change 2*(-g n W)*(-g V W)≤_
  calc
    _ ≤ 2*(L*(Real.sqrt β)⁻¹)*((Real.sqrt p)⁻¹*(Real.sqrt β)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left nb (by norm_num)) vb vpos.le
        (mul_nonneg (by norm_num) (mul_nonneg L₀ (inv_nonneg.mpr βs.le)))
    _ = 2*L/(β*Real.sqrt p) := by
      conv_rhs => rw [←Real.sq_sqrt β₀.le]
      field_simp [βs.ne',ps.ne'] <;> ring

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- On the true fixed outer rim the original Killing square and the actual
two pressure floors pay the *registered* comparison angle of this same
graph and the one fixed late defining function. In particular the weighted
maximum estimate need not ask for a bound between two arbitrary observers. -/
theorem c30rTod2_the_same_fixed_stationary_outer_rim_pays_the_registered_late_comparison_angle_from_its_two_actual_pressures
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (u w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (c β k k' : ℝ) (β₀ : 0<β) (k₀ : 0<k) (k'₀ : 0<k')
    (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (lor : ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (I a) (I b)) :
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let R := (F.nativeSharp s).registerSameHeight 0 u UC P
    let x := (A.chart p).symm y
    β≤ -chartB G z (eAxis 0) (eAxis 0) →
    k≤stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) z →
    k'≤graphActualClockSquare G θ z →
    R.writtenFixedComparisonAngle w x (A.chart x x) ∈
      Icc 1 (2*(Real.sqrt k)⁻¹/(β*Real.sqrt k')) := by
  intro G z θ R x B₀ pk pw
  let n := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z
  have gread : G z=F.G s p y := F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
  have sy : (G z).transpose=G z := by rw [gread]; exact F.symmetric s p y Y
  have det : IsUnit (G z).det := by rw [gread]; exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
  have inv : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,sy]
  let P₁ := stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) z
  have pn : 0<P₁ := k₀.trans_le pk
  have nn : chartB G z n n = -1 :=
    actualGraph_written_same_physical_normal_is_unit G (actualFillingNativeGraphSlope A u p) z sy det inv pn
  have bil (a b : SpaceTimeModel) : chartB G z a b=graphMinkowskiPair (I a) (I b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b sy).symm.trans
      ((congrArg (fun M : Matrix Ix4 Ix4 ℝ=>actualFillingPair4 M a b) gread).trans (lor a b))
  have zy : (actualAxisRepack z).2=y := by
    simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have dw : DifferentiableAt ℝ (w∘(A.chart p).symm) (actualAxisRepack z).2 := by
    rw [zy]
    exact ((WC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have tθ : fderiv ℝ θ z (eAxis 0)=1 := by
    have t := congrFun (c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w∘(A.chart p).symm) c z dw) (0:Ix4)
    exact t
  have Taxis : actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_axis0]
  have h : actualFillingNativeGraphSlope A u p z=
      fun i=>fderiv ℝ (u∘(A.chart p).symm) y (endUnitAxis i) := by
    funext i
    change fderiv ℝ (u∘(A.chart p).symm) (actualAxisRepack z).2 (endUnitAxis i)=_
    rw [zy]
  have N : -chartB G z n (eAxis 0)=(Real.sqrt P₁)⁻¹ := by
    change -chartB G z (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z) (eAxis 0)=_
    rw [←Taxis,actualGraph_written_same_physical_normal_lowering G _ z sy det,h,
      c30rLead14_actual_graph_conormal_coordinates_read_native_derivative,map_zero,sub_zero]
    rw [neg_div,neg_neg,one_div]
  have B := c30rTod2_same_true_temporal_observer_angle_on_the_fixed_timelike_axis G z n θ sy det I bil nn
    β k' (Real.sqrt k)⁻¹ β₀ k'₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) B₀ pw tθ
    (by rw [N]; exact inv_pos.mpr (Real.sqrt_pos.mpr pn))
    (by rw [N]; exact (inv_le_inv₀ (Real.sqrt_pos.mpr pn) (Real.sqrt_pos.mpr k₀)).mpr (Real.sqrt_le_sqrt pk))
  have R₀ := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F s u w UC WC P p y Y 0 c
  change R.writtenFixedComparisonAngle w x (A.chart x x)=
    -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)) z)
      (graphActualTemporalObserver G θ z) at R₀
  have sameSlope : actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)=actualFillingNativeGraphSlope A u p := by
    funext q i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (u∘(A.chart p).symm) (actualAxisRepack q).2 i
  rw [sameSlope] at R₀
  rw [R₀]
  exact B

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_fixed_stationary_outer_rim_pays_the_registered_late_comparison_angle_from_its_two_actual_pressures
