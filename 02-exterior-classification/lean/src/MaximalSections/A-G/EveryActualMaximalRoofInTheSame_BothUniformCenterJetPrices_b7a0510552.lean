import C30RTod5TheActualBoundedOldMaximalSectionPaysItsOwnUniformCartesianPressureAndSlopeAllTheWayDownItsTrueHarmonicTailR3
namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- The old and all positive deformed harmonic logarithmic receivers use
precisely the same wall. Its genuine main-angle estimate converts to a
positive native graph pressure and three bounded derivatives, uniformly
over all the actual maximal roofs with bounded written heights. -/
theorem c30rTod5_one_true_harmonic_log_wall_turns_the_same_geometric_maximality_into_uniform_center_pressure_and_slope_prices
    (a b C L:ℝ)(a0:0≤a)(b0:0≤b)(C0:0≤C)(L0:0<L):
    let O:=c30rTod5HarmonicComparisonOpenSpatialBox
    let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
    let K:=c30rTod5ClosedRectangularPhysicalComparisonBox 2 18 18
    let φ:=c30rTod5TrueRectangularLogWallClock (1/4) (1/4) ((1:ℝ)+1)
    let x:=endUnitAxis (0:Ix3)
    ∃p>0,∃D≥0,∀(G:Cov2)(h:V→ℝ)(n:V→E),
    let J:=actualGraphTiltedRepackImmersion h
    let z:=J x
    ContDiffOn ℝ ∞ h O→ContDiffOn ℝ ∞ n O→(∀x∈O,|h x|≤1)→
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).transpose=G z ∧
      ∃I:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (I v) (I w))→
    (∀z∈K,(G z).det<0 ∧ (1/2:ℝ)≤ -G z 0 0 ∧ C30RLead14OriginalWeightedReserve G φ z a b C L)→
    (∀x∈O,chartB G (J x) (n x) (n x)= -1 ∧
      (∀v,chartB G (J x) (n x) (fderiv ℝ J x v)=0) ∧ actualGraphImmersionMaximalGauge G J n x=0 ∧
      chartB G (J x) (n x) (eAxis 0)<0)→
    p≤stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z ∧
    ∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤D:=by
  intro O W K φ x
  obtain ⟨M,M1,central⟩:=c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope
    1 (1/4) (1/4) a b C L zero_le_one (by norm_num) (by norm_num) a0 b0 C0 L0
  let p:ℝ:=(2*M*(Real.sqrt L)⁻¹)⁻¹^2
  let D:ℝ:=M*Real.sqrt a/(1/2)
  have mp:0<M:=zero_lt_one.trans_le M1
  have pp:0<p:=sq_pos_of_pos (inv_pos.mpr
    (mul_pos (mul_pos (by norm_num) mp) (inv_pos.mpr (Real.sqrt_pos.mpr L0))))
  have dd:0≤D:=by dsimp [D];positivity
  refine ⟨p,pp,D,dd,?_⟩
  intro G h n J z hs ns height gs sym frame geom
  obtain ⟨_,rad,_,Wo,Oo,WK,K17,jW⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph h height
  have gl(t:E)(ht:t∈W):L≤graphActualClockSquare G φ t:=((frame t (WK ht)).2.2).hL
  have unit(t:E)(ht:t∈W):IsUnit (G t).det:=isUnit_iff_ne_zero.mpr (frame t (WK ht)).1.ne
  have gv(t:E)(ht:t∈W):chartB G t (eAxis 0) (eAxis 0)<0:=by
    have S:chartB G t (eAxis 0) (eAxis 0)=G t 0 0:=by simp [chartB_eval,eAxis]
    rw [S]
    linarith only [(frame t (WK ht)).2.1]
  let K₁:={v:V| |c30rTod5FiniteComparisonLog 17 v|≤17 ∧ |v 1|≤17 ∧ |v 2|≤17}
  obtain ⟨_,_,_,_,_,_,read,_,_⟩:=
    c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box
      17 17 (by norm_num) (by norm_num)
  have sub:K₁⊆O:=by
    intro v Vv
    have b:=(read v).mp Vv
    refine ⟨⟨(Real.exp_lt_exp.mpr (by norm_num:(-18:ℝ)< -17)).trans_le b.1.1,
      b.1.2.trans_lt (Real.exp_lt_exp.mpr (by norm_num:(17:ℝ)<18))⟩,
      ⟨by linarith only [b.2.1.1],by linarith only [b.2.1.2]⟩,
      ⟨by linarith only [b.2.2.1],by linarith only [b.2.2.2]⟩⟩
  have x0:x 0=1:=by simp [x,endUnitAxis]
  have x1:x 1=0:=by simp [x,endUnitAxis]
  have x2:x 2=0:=by simp [x,endUnitAxis]
  have xK:x∈K₁:=(read x).mpr (by
    rw [x0,x1,x2]
    refine ⟨⟨?_,?_⟩,by constructor <;> norm_num,by constructor <;> norm_num⟩
    · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -(17:ℝ)≤0 by norm_num)
    · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ)≤17 by norm_num))
  have xO:x∈O:=sub xK
  have zW:z∈W:=jW xO
  have angle:-chartB G z (n x) (graphActualTemporalObserver G (axisRead 0) z)≤M:=by
    have t:=central G O W h n
    have size:(1:ℝ)+(2*1+2)/(1/4)=17:=by norm_num
    simp only [size] at t
    exact t Oo Wo sub (fun z Z=>rad z (WK Z)) gs unit (fun z hz=>(sym z hz).1) (fun z hz=>(sym z hz).2)
      (fun z Z=>L0.trans_le (gl z Z)) hs ns jW (fun y Y=>height y (sub Y))
      (fun y hy=>let q:=geom y hy;⟨q.1,q.2.1,q.2.2.1,gv _ (jW hy),q.2.2.2⟩)
      (fun z Z=>(frame z (WK (K17 Z))).2.2) x x0 x1 x2
  have Vc:fderiv ℝ φ z=axisRead 0:=
    (c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
      1 (1/4) (1/4) zero_le_one (by norm_num) (by norm_num) z (rad z (WK zW))).2.2.2.2.2.2 x0 x1 x2
  have cov:graphActualClockCovector φ z=graphActualClockCovector (axisRead 0) z:=by
    funext i
    change fderiv ℝ φ z (eAxis i)=fderiv ℝ (axisRead 0) z (eAxis i)
    rw [Vc,(axisRead 0).fderiv]
  have low:L≤graphActualClockSquare G (axisRead 0) z:=by
    have h:=gl z zW
    unfold graphActualClockSquare graphActualClockGradient at h ⊢
    rwa [cov] at h
  have tim:(1/2:ℝ)^2≤ -G z 0 0:=le_trans (by norm_num) (frame z (WK zW)).2.1
  have jet:=c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
    G h x (n x) M a L (1/2) a0 L0 (by norm_num)
    ((hs.contDiffAt (Oo.mem_nhds xO)).differentiableAt (by simp))
    (sym z zW).1 (unit z zW) (sym z zW).2 low tim ((frame z (WK zW)).2.2.gVal)
    (geom x xO).1 (geom x xO).2.2.2 (geom x xO).2.1 angle
  exact ⟨jet.2,jet.1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_harmonic_log_wall_turns_the_same_geometric_maximality_into_uniform_center_pressure_and_slope_prices
