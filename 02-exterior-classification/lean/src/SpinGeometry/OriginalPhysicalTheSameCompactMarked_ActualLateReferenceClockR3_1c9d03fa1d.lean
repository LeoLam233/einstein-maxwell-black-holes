import C30RSeatSpin.OriginalPhysicalTheAbsoluteCrossAngleOfTwoNativeClocksIsPolarizedByTheirThreeActualConormalPressuresR3
import C30RTod5TheSameTemporalComparisonPressureOpensOneWholePhysicalBufferAtAllNearbyClosedParametersR2

/-! A fixed true closed original rim needs only one measured absolute
affine angle. The second reference is the SAME actual late solution;
its already positive centered pressure, together with the polarization
of the two fixed clock pressures, earns the second angle on the rim.
Neither moving slope estimates nor continuous choices of centre chart
or of a future normal are additional assumptions. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

private theorem c30rTod2_absolute_unit_observer_angle_is_under_twice_its_two_true_comparison_angles
    (G : Cov2) (z n U W : E) (sy : (G z).transpose=G z)
    (L : E≃L[ℝ]E) (frame : ∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
    (nn : chartB G z n n= -1) (uu : chartB G z U U= -1) (ww : chartB G z W W= -1) :
    |chartB G z n W| ≤ 2 * |chartB G z n U| * |chartB G z U W| := by
  let b := chartB G z
  have same (a d : E) : b a d=b d a :=
    c30rLead14_written_symm_of_same_matrix G z a d
      (fun i j=>(congrArg (fun R : Matrix Ix4 Ix4 ℝ=>R i j) sy).symm)
  have chooseSide (v : E) (unit : b v v= -1) :
      ∃ v' : E,(v'=v∨v'= -v) ∧ b v' v'= -1 ∧ 0< -b v' U ∧ -b v' U=|b v U| := by
    have nz : b v U≠0 := by
      intro e
      exact c30rTod5_written_timelike_pair_does_not_vanish (L v) (L U)
        (by rw [←frame,unit]; norm_num) (by rw [←frame,uu]; norm_num) ((frame v U).symm.trans e)
    rcases lt_or_gt_of_ne nz with h|h
    · exact ⟨v,Or.inl rfl,unit,neg_pos.mpr h,(abs_of_neg h).symm⟩
    · refine ⟨-v,Or.inr rfl,?_,?_,?_⟩
      · simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using unit
      · simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using h
      · simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg,abs_of_pos h]
  obtain ⟨n',en,nu,np,nread⟩ := chooseSide n nn
  obtain ⟨W',ew,wu,wp,wread⟩ := chooseSide W ww
  obtain ⟨h,hi⟩ :=
    c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n' U W' sy L frame nu uu wu np wp
  have eq : |b n' W'|=|b n W| := by
    rcases en with rfl|rfl <;> rcases ew with rfl|rfl <;>
      simp only [map_neg,ContinuousLinearMap.neg_apply,abs_neg]
  rw [same W U] at wread
  rw [←eq,abs_of_nonpos (by linarith only [h] : b n' W'≤0),←nread,←wread]
  exact hi

variable {B : Type*} [TopologicalSpace B] [ChartedSpace V B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_same_absolute_affine_price_on_a_true_compact_marked_rim_controls_the_actual_late_reference_without_a_second_measured_normal
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×V=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : E≃L[ℝ]E,∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (Mark : Set B) (compact : IsCompact Mark)
    (w : B→ℝ) (wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ)
    (uc : ∀ n p,ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target)
    (ad : ∀ n,(F.nativeSharp (t n).val).pressureAdmissible 0 (u n))
    (ε : ℝ) (εp : 0<ε)
    (P₀ : ∀ r∈Icc δ (1:ℝ),∀ x∈Mark,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((fun _=>0)∘(A.chart x).symm))
    (Pw : ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈Mark,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm))
    (N : ℕ) (m : ℝ) (mp : 1≤m)
    (price : ∀ n≥N,∀ x∈Mark,
      |((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (ad n)).writtenFixedComparisonAngle
        (fun _=>0) x (A.chart x x)|≤m) :
    ∃ N' M,1≤M ∧ ∀ n≥N',∀ x∈Mark,
      ((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (ad n)).writtenFixedComparisonAngle
        w x (A.chart x x)≤M := by
  let I := Icc δ (1:ℝ)
  let J : Set I := {r | |r.val-s.val|≤ε/2}
  let K : Set (I×B) := J×ˢMark
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have Jc : IsCompact J :=
    (isClosed_le (continuous_subtype_val.sub continuous_const).abs continuous_const).isCompact
  have Kc : IsCompact K := Jc.prod compact
  let zero : B→ℝ := fun _=>0
  have zc : ∀ p,ContDiffOn ℝ 2 (zero∘(A.chart p).symm) (A.chart p).target := fun _=>contDiffOn_const
  have nc : ∀ p,ContDiffOn ℝ 2 ((-w)∘(A.chart p).symm) (A.chart p).target := by
    intro p
    simpa only [Function.comp_def,Pi.neg_apply] using (wc p).neg
  let P (f : B→ℝ) (v : I×B) :=
    actualFillingCenteredNativePressure A (F.nativeSharp v.1.val) 0 v.2 (f∘(A.chart v.2).symm)
  have cont (f : B→ℝ) (fc : ∀ p,ContDiffOn ℝ 2 (f∘(A.chart p).symm) (A.chart p).target) :
      Continuous (P f) :=
    c30rTod5_the_fixed_height_pressure_is_jointly_continuous_on_the_original_closed_parameter_and_orbit_base
      A F δ joint f fc
  have zeroPos (v : I×B) (vK : v∈K) : 0<P zero v := P₀ v.1.val v.1.property v.2 vK.2
  have wPos (v : I×B) (vK : v∈K) : 0<P w v :=
    Pw v.1.val v.1.property (vK.1.trans_lt (by linarith only [εp])) v.2 vK.2
  let C (v : I×B) := ((P (-w) v-4*P zero v-P w v)/4)/(Real.sqrt (P zero v)*Real.sqrt (P w v))
  have Cc : ContinuousOn C K := by
    apply ContinuousOn.div
    · exact ((((cont (-w) nc).sub (continuous_const.mul (cont zero zc))).sub (cont w wc)).div_const 4).continuousOn
    · exact ((Real.continuous_sqrt.comp (cont zero zc)).mul
        (Real.continuous_sqrt.comp (cont w wc))).continuousOn
    · intro v vK
      exact (mul_pos (Real.sqrt_pos.mpr (zeroPos v vK)) (Real.sqrt_pos.mpr (wPos v vK))).ne'
  obtain ⟨c,upper⟩ := (Kc.image_of_continuousOn Cc.abs).bddAbove
  let K₁ := max 0 c
  have uniform (v : I×B) (vK : v∈K) : |C v|≤K₁ :=
    (upper (mem_image_of_mem (fun z=>|C z|) vK)).trans (le_max_right _ _)
  have tt : Tendsto (fun n=>((t n).val:ℝ)) atTop (𝓝 s.val) :=
    (continuous_subtype_val.continuousAt : ContinuousAt (fun r : I=>r.val) s).tendsto.comp ts
  have near : ∀ᶠ n in atTop,t n∈J := by
    filter_upwards [Metric.tendsto_nhds.mp tt (ε/2) (half_pos εp)] with n h
    change |(t n).val-s.val|≤ε/2
    simpa only [Real.dist_eq] using h.le
  obtain ⟨n₀,late⟩ := eventually_atTop.mp near
  refine ⟨max N n₀,max 1 (2*m*K₁),le_max_left _ _,?_⟩
  intro i li x X
  let r := t i
  let y := A.chart x x
  have Y : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have yx : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  let G := (F.nativeSharp r.val).metricAt 0 x
  let z := actualFillingNativeADMRead x y
  let Q : E→L[ℝ]V := (ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
  have zy : Q z=y := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let clk (f : B→ℝ) := c30rTod5TrueComparisonClock (f∘(A.chart x).symm) 0
  have clkDiff (f : B→ℝ) (fc : ∀ p,ContDiffOn ℝ 2 (f∘(A.chart p).symm) (A.chart p).target) :
      DifferentiableAt ℝ (clk f) z := by
    have hd : DifferentiableAt ℝ (f∘(A.chart x).symm) (Q z) := by
      rw [zy]
      exact ((fc x).contDiffAt ((A.chart x).open_target.mem_nhds Y)).differentiableAt (by simp)
    change DifferentiableAt ℝ (fun a=>(axisRead 0) a-((f∘(A.chart x).symm)∘Q) a+0) z
    exact ((axisRead 0).differentiableAt.sub (hd.comp z Q.differentiableAt)).add (differentiableAt_const 0)
  have readP (f : B→ℝ) (fc : ∀ p,ContDiffOn ℝ 2 (f∘(A.chart p).symm) (A.chart p).target) :
      graphActualClockSquare G (clk f) z=P f (r,x) := by
    have h := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp r.val) 0 f fc x y Y 0 0
    change graphActualClockSquare ((F.nativeSharp r.val).metricAt 0 x)
      (c30rTod5TrueComparisonClock (f∘(A.chart x).symm) 0) (actualAxisRepack.symm (0,y))=
        actualFillingCenteredNativePressure A (F.nativeSharp r.val) 0 x (f∘(A.chart x).symm)
    simpa only [yx] using h
  have trueK : (r,x)∈K := ⟨late i ((le_max_right N n₀).trans li),X⟩
  have met : G z=F.G r.val x y := F.nativeSharpReadsAllOriginalMetricSlots r.val 0 x y
  have det : IsUnit (G z).det := by
    rw [met]
    exact isUnit_iff_ne_zero.mpr (F.negative r.val x y Y).ne
  have sy : (G z).transpose=G z := by
    rw [met]
    exact F.symmetric r.val x y Y
  have syd : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,sy]
  obtain ⟨L,frame⟩ := Lor r.val r.property x y Y
  have fr (a b : E) : chartB G z a b=graphMinkowskiPair (L a) (L b) := by
    rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b sy,met]
    exact frame a b
  have a₀ : 0<graphActualClockSquare G (clk zero) z := (readP zero zc).symm ▸ zeroPos (r,x) trueK
  have a₁ : 0<graphActualClockSquare G (clk w) z := (readP w wc).symm ▸ wPos (r,x) trueK
  have crossClock : (fun a=>2*clk zero a-clk w a)=clk (-w) := by
    funext a
    simp only [clk,c30rTod5TrueComparisonClock,zero,Function.comp_apply,Pi.neg_apply,sub_zero,add_zero]
    ring
  let U := graphActualTemporalObserver G (clk zero) z
  let W := graphActualTemporalObserver G (clk w) z
  have crossEq := c30rTod2_the_same_two_true_clock_observers_have_their_exact_pairing_from_the_actual_zero_fixed_and_opposite_signed_conormals
    G z (clk zero) (clk w) (clkDiff zero zc) (clkDiff w wc) det sy a₀ a₁
  have cross : |chartB G z U W|≤K₁ := by
    change chartB G z U W=((graphActualClockSquare G (fun a=>2*clk zero a-clk w a) z-
      4*graphActualClockSquare G (clk zero) z-graphActualClockSquare G (clk w) z)/4)/
      (Real.sqrt (graphActualClockSquare G (clk zero) z)*Real.sqrt (graphActualClockSquare G (clk w) z)) at crossEq
    rw [crossClock,readP (-w) nc,readP zero zc,readP w wc] at crossEq
    rw [crossEq]
    exact uniform (r,x) trueK
  let n := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A (u i) x) z
  have np : 0<stationaryGraphPressure G (actualFillingNativeGraphSlope A (u i) x) z := ad i x y Y
  have nU : chartB G z n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit G (actualFillingNativeGraphSlope A (u i) x) z sy det syd np
  have rewriteAngle (f : B→ℝ) (fc : ∀ p,ContDiffOn ℝ 2 (f∘(A.chart p).symm) (A.chart p).target) :
      ((F.nativeSharp r.val).registerSameHeight 0 (u i) (uc i) (ad i)).writtenFixedComparisonAngle
        f x y= -chartB G z n (graphActualTemporalObserver G (clk f) z) := by
    have e := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
      A F r.val (u i) f (uc i) fc (ad i) x y Y 0 0
    have slope : actualGraphVerticalPhysicalSlope (u i∘(A.chart x).symm)=actualFillingNativeGraphSlope A (u i) x := by
      funext a j
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (u i∘(A.chart x).symm) (actualAxisRepack a).2 j
    rw [yx,slope] at e
    exact e
  have observed := price i ((le_max_left N n₀).trans li) x X
  change |((F.nativeSharp r.val).registerSameHeight 0 (u i) (uc i) (ad i)).writtenFixedComparisonAngle zero x y|≤m at observed
  rw [rewriteAngle zero zc,abs_neg] at observed
  have other := c30rTod2_absolute_unit_observer_angle_is_under_twice_its_two_true_comparison_angles
    G z n U W sy L fr nU (actualGraph_temporalObserver_unit _ _ _ det a₀) (actualGraph_temporalObserver_unit _ _ _ det a₁)
  have measure : |chartB G z n U|≤m := observed
  have twice : 2*|chartB G z n U|≤2*m := mul_le_mul_of_nonneg_left measure (by norm_num)
  have nn : 0≤2*m := mul_nonneg (by norm_num) (zero_le_one.trans mp)
  have join : (2*|chartB G z n U|)*|chartB G z U W|≤(2*m)*K₁ :=
    mul_le_mul twice cross (abs_nonneg _) nn
  rw [rewriteAngle w wc]
  exact (neg_le_abs _).trans (other.trans (join.trans (le_max_right _ _)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_absolute_affine_price_on_a_true_compact_marked_rim_controls_the_actual_late_reference_without_a_second_measured_normal
