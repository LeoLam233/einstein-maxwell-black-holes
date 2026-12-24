import C30RTod5TheActualSmallQuadraticWallPaysItsThreeClockJetsOnEveryOwnRealComparisonCubeWithoutAnyJointParameterProofR3
import C30RTod5TheSameActualBufferedExtremeMetricPaysOneFixedSmallWallAndUniformWeightsOnEveryOwnMovingPhysicalCube
import C30RTod5TheAlreadyMeasuredInverseExtremeClockKeepsAUniformTemporalMarginForItsOwnSmallFixedSpatialWallR3
import C30RTod5TheGenuineSmallExtremeComparisonWallHasItsOwnCompactPhysicalBufferApertureAndCentralTimeCoframeR5
import C30RTod5TheOriginalExtremeSmallHeightOnItsOwnFixedPositiveBufferPaysItsMeasuredCentralTimeAngleWithoutAnyBoundarySlopeR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "D" => @normActualOrdinaryPartial E _ _

private theorem tod5_any_smooth_clock_has_continuous_inverse_square_in_its_actual_nondegenerate_room
    (G:Cov2)(φ:E→ℝ)(W:Set E)(Wo:IsOpen W)
    (gS:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)(det:∀z∈W,(G z).det≠0)
    (φS:ContDiff ℝ ∞ φ):
    ContinuousOn (graphActualClockSquare G φ) W:=by
  let A(i:Ix4)(z:E):ℝ:=graphActualClockCovector φ z i
  have A9(i:Ix4):ContDiffOn ℝ ∞ (A i) W:=
    (((φS.contDiffOn : ContDiffOn ℝ ∞ φ W).fderiv_of_isOpen Wo (m:=∞) (by simp)).clm_apply contDiffOn_const)
  have I(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>(G y)⁻¹ i j) W:=
    actualMatrix_inverse_coefficient_contDiffOn W G gS det i j
  have s:ContDiffOn ℝ ∞ (fun z=>-(∑i:Ix4,∑j:Ix4,A i z*((G z)⁻¹ i j*A j z))) W:=
    (ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>(A9 i).mul ((I i j).mul (A9 j))))).neg
  apply s.continuousOn.congr
  intro z _
  simp only [graphActualClockSquare,graphActualClockGradient,Matrix.mulVec,
    dotProduct,Finset.mul_sum,A]

/-- In the original extreme window take the same actual small graph
and a fixed-width physical cube around each center. Only the elementary
clock wall slides. Uniform true metric jets and the original time
aperture give the same time-angle bound all the way across the fixed
interior, with no boundary-slope input and no differentiability in
the scale parameter. -/
theorem c30rTod5_the_actual_small_extreme_old_graphs_pay_their_same_time_angle_uniformly_at_every_real_comparison_center
    {I:Type*}(F:Set I)(G:I→Cov2)(U:Set V)(W K:Set E)(S:Set V)
    (Uo:IsOpen U)(Wo:IsOpen W)(KW:K⊆W)
    (r B b l:ℝ)(rp:0<r)(B0:0≤B)(b0:0≤b)(lp:0<l)
    (gS:∀e∈F,∀i j,ContDiffOn ℝ ∞ (fun z=>G e z i j) W)
    (gT:∀e∈F,∀z∈W,IsUnit (G e z).det ∧ (G e z).transpose=G e z ∧
      ∃L:E≃L[ℝ]E,∀v w,chartB (G e) z v w=graphMinkowskiPair (L v) (L w))
    (pG:∀e∈F,∀i j,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun w=>G e w i j) z‖≤B)
    (pI:∀e∈F,∀z∈K,graphMatrixPrice (G e z)⁻¹ b)
    (time:∀e∈F,∀z∈K,l≤graphActualClockSquare (G e) (axisRead 0) z)
    (h:I→V→ℝ)(n:I→V→E)
    (hS:∀e∈F,ContDiffOn ℝ ∞ (h e) U)(nS:∀e∈F,ContDiffOn ℝ ∞ (n e) U)
    (jW:∀e∈F,MapsTo (actualGraphTiltedRepackImmersion (h e)) U W)
    (geom:∀e∈F,∀x∈U,
      let j:=actualGraphTiltedRepackImmersion (h e)
      chartB (G e) (j x) (n e x) (n e x)= -1 ∧
      (∀v,chartB (G e) (j x) (n e x) (fderiv ℝ j x v)=0) ∧
      actualGraphImmersionMaximalGauge (G e) j (n e) x=0 ∧
      chartB (G e) (j x) (eAxis 0) (eAxis 0)<0 ∧
      chartB (G e) (j x) (n e x) (eAxis 0)<0)
    (inside:∀e∈F,∀p∈S,∀x:V,(∀i:Ix3,|x i-p i|≤r)→
      x∈U ∧ actualGraphTiltedRepackImmersion (h e) x∈K):
    ∃m>0,∃M≥1,∀e∈F,∀p∈S,(∀x:V,(∀i:Ix3,|x i-p i|≤r)→|h e x|≤m/4)→
      let z:=actualGraphTiltedRepackImmersion (h e) p;
      -chartB (G e) z (n e p) (graphActualTemporalObserver (G e) (axisRead 0) z)≤M:=by
  obtain ⟨η,ηp,a,a0,C,C0,fs,price⟩:=
    c30rTod5_every_center_of_the_same_extreme_physical_metric_family_gets_one_uniform_small_wall_width_and_its_full_ambient_reserve
      F G W K S Wo KW r B b l rp B0 b0 lp gS pG pI time
  let m:=η*r/12
  have mp:0<m:=div_pos (mul_pos ηp rp) (by norm_num)
  let Φ:=c30rTod5OriginalSmallExtremeClock m r
  let Cube(p:V):Set V:={x|∀i:Ix3,|x i-p i|≤r}
  obtain ⟨M,M1,compare⟩:=
    c30rTod5_the_same_genuine_small_extreme_maximal_roof_pays_its_central_time_angle_in_its_own_fixed_positive_pressure_window
      a b C (l/2) m (m/4) a0 b0 C0 (half_pos lp) (by positivity) (by linarith only [mp])
  refine ⟨m,mp,M,M1,?_⟩
  intro e eF p pS small
  obtain ⟨P,kc,Pc,PK,Pid,_,_,t1,_,cen,g⟩:=
    c30rTod5_one_fixed_small_physical_wall_of_the_actual_extreme_zoom_has_its_whole_compact_buffer_and_true_clock_derivative
      p r η rp ηp
  let j:=actualGraphTiltedRepackImmersion (h e)
  let Ws:=W∩{z:E|0<graphActualClockSquare (G e) (Φ p) z}
  let Us:=U∩j⁻¹'Ws
  have sq:=tod5_any_smooth_clock_has_continuous_inverse_square_in_its_actual_nondegenerate_room
    (G e) (Φ p) W Wo (gS e eF) (fun z hz=>(isUnit_iff_ne_zero.mp (gT e eF z hz).1)) (fs p)
  have WsO:IsOpen Ws:=by
    rw [_root_.isOpen_iff_mem_nhds]
    intro z hz
    have b:ContinuousAt (graphActualClockSquare (G e) (Φ p)) z:=
      sq.continuousAt (Wo.mem_nhds hz.1)
    have h:{y:E|0<graphActualClockSquare (G e) (Φ p) y}∈𝓝 z:=b (Ioi_mem_nhds hz.2)
    exact inter_mem (Wo.mem_nhds hz.1) h
  have jC:ContinuousOn j U:=actualAxisRepack.symm.continuous.comp_continuousOn
    ((hS e eF).continuousOn.prodMk continuousOn_id)
  have UsO:IsOpen Us:=by
    rw [_root_.isOpen_iff_mem_nhds]
    intro x hx
    have h:ContinuousAt j x:=jC.continuousAt (Uo.mem_nhds hx.1)
    exact inter_mem (Uo.mem_nhds hx.1) (h (WsO.mem_nhds hx.2))
  have openC:Cube p⊆Us:=by
    intro x xC
    obtain ⟨xu,xk⟩:=inside e eF p pS x xC
    have exactRead:(actualAxisRepack (j x)).2=x:=by
      change (actualAxisRepack (actualAxisRepack.symm (h e x,x))).2=x
      rw [actualAxisRepack.apply_symm_apply]
    refine ⟨xu,KW xk,?_⟩
    have room:∀i:Ix3,|(j x) i.succ-p i|≤r:=show (actualAxisRepack (j x)).2∈Cube p from exactRead.symm▸xC
    exact (half_pos lp).trans_le ((price e eF p pS (j x) xk room).1)
  obtain ⟨hi,edge,mem,good⟩:=g (h e) small
  have newGeom(x:V)(xu:x∈Us):
      chartB (G e) (j x) (n e x) (n e x)= -1 ∧
      (∀v,chartB (G e) (j x) (n e x) (fderiv ℝ j x v)=0) ∧
      actualGraphImmersionMaximalGauge (G e) j (n e) x=0 ∧
      chartB (G e) (j x) (eAxis 0) (eAxis 0)<0 ∧
      chartB (G e) (j x) (n e x) (eAxis 0)<0 ∧
      0<fderiv ℝ (Φ p) (j x) (eAxis 0):=by
    obtain ⟨a,b,c,d,e'⟩:=geom e eF x xu.1
    exact ⟨a,b,c,d,e',by rw [show fderiv ℝ (Φ p) (j x) (eAxis 0)=1 from t1 (j x)];norm_num⟩
  have pp(x:V)(hx:x∈Cube p):C30RLead14OriginalWeightedReserve (G e) (Φ p) (j x) a b C (l/2):=by
    have rr:(actualAxisRepack (j x)).2=x:=by
      change (actualAxisRepack (actualAxisRepack.symm (h e x,x))).2=x
      rw [actualAxisRepack.apply_symm_apply]
    have room:∀i:Ix3,|(j x) i.succ-p i|≤r:=show (actualAxisRepack (j x)).2∈Cube p from rr.symm▸hx
    exact (price e eF p pS (j x) (inside e eF p pS x hx).2 room).2
  exact compare (G e) (Φ p) Us (Cube p) Ws (h e) (n e) P
    UsO WsO kc openC Pc PK Pid
    (fun i j=>(gS e eF i j).mono (fun _ hz=>hz.1)) (fun z hz=>(gT e eF z hz.1).1)
    (fun z hz=>(gT e eF z hz.1).2.1) (fun z hz=>(gT e eF z hz.1).2.2)
    ((fs p).contDiffOn.of_le (by simp)) (fun z hz=>hz.2) ((hS e eF).mono (fun _ hx=>hx.1))
    ((nS e eF).mono (fun _ hx=>hx.1)) (fun x hx=>hx.2) newGeom pp hi edge p mem good (cen (h e p))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_small_extreme_old_graphs_pay_their_same_time_angle_uniformly_at_every_real_comparison_center
