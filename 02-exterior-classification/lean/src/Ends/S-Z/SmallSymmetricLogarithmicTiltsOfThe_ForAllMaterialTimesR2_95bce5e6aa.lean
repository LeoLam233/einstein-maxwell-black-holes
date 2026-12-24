import C30RSeatEndsTheUniformAllParameterPhysicalSharpTensorRemainderAndTimelikeStationaryModelGiveOneInverseClockMarginOnEachCompactExtremeLaunchRoom
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod4
open scoped BigOperators Topology Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

/-- The row of d(log r) in the registered scaled radial axis. -/
def originalExtremeScaledRatioLogRow (r:ℝ):Ix4→ℝ := r⁻¹ • (fun i:Ix4 => axisRead 1 (eAxis i))

theorem one_compact_positive_ratio_and_angular_window_controls_every_true_logarithmic_tilt_of_the_entire_scaled_clock_for_both_signs_and_all_material_times
 (K:Set (ℝ×Ω))(kc:IsCompact K)(positive:∀q∈K,0<q.1)
 (L:(ℝ×Ω)→Matrix Ix4 Ix4 ℝ)(lc:ContinuousOn L K)
 (valid:∀q∈K,(L q).det<0 ∧ c30rTod5ActualClockDualSquare (L q) stationTime<0)
 (G:ℝ→E→Matrix Ix4 Ix4 ℝ)(δ:ℝ)(dp:0<δ)
 (rate:∀i j:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀z:E,∀h:(axisRead 1 z,chargedGaussianAngleProjection z)∈K,
    |G ε z i j-L (axisRead 1 z,chargedGaussianAngleProjection z) i j|≤B*ε):
 ∃ε₀>0,∃c>0,∃m>0,ε₀≤δ ∧
  ∀ε∈Ioo (0:ℝ) ε₀,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→∀slope:ℝ,|slope|≤c→
  (G ε z).det<0 ∧ c30rTod5ActualClockDualSquare (G ε z)
   (stationTime+slope • originalExtremeScaledRatioLogRow (axisRead 1 z))≤ -m:=by
 classical
 let P:=fun q:ℝ×Ω=>(L q,stationTime)
 obtain ⟨m,mp,θ,tp,safe⟩:=c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin K kc P (lc.prodMk continuousOn_const) valid
 have rc:ContinuousOn (fun q:ℝ×Ω=>originalExtremeScaledRatioLogRow q.1) K:=by
  exact (continuous_fst.continuousOn.inv₀ (fun q hq=>(positive q hq).ne')).smul continuousOn_const
 obtain ⟨A,upper⟩:=(kc.image_of_continuousOn rc.norm).bddAbove
 let D:=max A 0+1
 have Dp:0<D:=by have z:=le_max_right A (0:ℝ);dsimp [D];linarith
 have rb(q:ℝ×Ω)(h:q∈K):‖originalExtremeScaledRatioLogRow q.1‖≤D:=
    ((upper (mem_image_of_mem _ h)).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
 choose B B0 bd using rate
 let Bsum:=1+∑i:Ix4,∑j:Ix4,B i j
 have pp:0<Bsum:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>B0 i j)))
 have each(i j:Ix4):B i j≤Bsum:=by
   have a:B i j≤∑k:Ix4,B i k:=Finset.single_le_sum (fun k _=>B0 i k) (Finset.mem_univ j)
   have b:(∑k:Ix4,B i k)≤∑l:Ix4,∑k:Ix4,B l k:=Finset.single_le_sum (fun l _=>Finset.sum_nonneg (fun k _=>B0 l k)) (Finset.mem_univ i)
   exact (a.trans b).trans (le_add_of_nonneg_left zero_le_one)
 let c:=θ/(2*D)
 have cp:0<c:=div_pos tp (mul_pos (by norm_num) Dp)
 refine ⟨min δ (θ/Bsum),lt_min dp (div_pos tp pp),c,cp,m,mp,min_le_left _ _,?_⟩
 intro ε er z hz slope hslope
 let q:ℝ×Ω:=(axisRead 1 z,chargedGaussianAngleProjection z)
 have hq:q∈K:=hz
 have eps:ε∈Ioo (0:ℝ) δ:=⟨er.1,er.2.trans_le (min_le_left _ _)⟩
 have pd:Bsum*ε<θ:=by rw [mul_comm];exact (lt_div_iff₀ pp).mp (er.2.trans_le (min_le_right _ _))
 have mat:‖G ε z-L q‖<θ:=by
   apply lt_of_le_of_lt _ pd
   rw [Matrix.norm_le_iff (mul_nonneg pp.le er.1.le)]
   intro i j;exact (Real.norm_eq_abs _).trans_le ((bd i j ε eps z hz).trans (mul_le_mul_of_nonneg_right (each i j) er.1.le))
 have tilt:‖slope • originalExtremeScaledRatioLogRow q.1‖<θ:=by
   rw [norm_smul,Real.norm_eq_abs]
   calc
    _≤c*D:=mul_le_mul hslope (rb q hq) (norm_nonneg _) cp.le
    _=θ/2:=by dsimp [c];field_simp [Dp.ne']
    _<θ:=by linarith
 apply safe q hq (G ε z,stationTime+slope • originalExtremeScaledRatioLogRow q.1)
 rw [dist_eq_norm,Prod.norm_def]
 change max ‖G ε z-L q‖ ‖stationTime+slope • originalExtremeScaledRatioLogRow q.1-stationTime‖<θ
 rw [add_sub_cancel_left]
 exact max_lt mat tilt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_compact_positive_ratio_and_angular_window_controls_every_true_logarithmic_tilt_of_the_entire_scaled_clock_for_both_signs_and_all_material_times
