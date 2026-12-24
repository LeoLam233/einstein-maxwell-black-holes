import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_LIMIT_MAXIMAL_GAUGE_NEEDS_PRESSURE_ONLY_ON_ITS_OWN_PHYSICAL_GRAPH_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_MAXIMAL_LIMIT_AND_ITS_ACTUAL_EXHAUSTION_POINTS_RECOVER_ONE_HIGHER_BAD_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_SAME_NATIVE_CLUSTER_AND_COMPACT
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_FULL_TILTED_JET_FLUX_IS_SMOOTH_ON_ITS_OWN_METRIC_INVERSE_AND_PRESSURE_R6

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphAffineTiltedKillingColumn (v : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (1,-v)

def actualGraphAffineTiltedOldSpatialRead (v : SpaceModel) (q : ℝ×SpaceModel) : SpaceModel :=
  q.2+q.1 • v

theorem actualGraph_affine_old_spatial_read_is_exactly_constant_on_the_same_written_stationary_line
    (v : SpaceModel) (y : SpaceTimeModel) (s : ℝ) :
    actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack (y+s • actualGraphAffineTiltedKillingColumn v))=
      actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack y) := by
  rw [map_add,map_smul]
  unfold actualGraphAffineTiltedKillingColumn
  rw [actualAxisRepack.apply_symm_apply]
  unfold actualGraphAffineTiltedOldSpatialRead
  change (actualAxisRepack y).2+s • (-v)+((actualAxisRepack y).1+s*1) • v=
    (actualAxisRepack y).2+(actualAxisRepack y).1 • v
  rw [mul_one,add_smul,smul_neg]
  abel

/-- The original Killing column in a fixed affine tilted room
is not solved as a new ODE. The full written metric factors
through the original stationary spatial labels, and the same
actual connection reads this fact as the Killing equation. -/
theorem actualGraph_the_same_written_stationary_metric_is_Killing_along_its_real_constant_affine_tilted_column
    (G : Cov2) (v : SpaceModel) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (C : ∀ y∈O,MetricConnectionAt G y)
    (A : SpaceModel→Matrix Ix4 Ix4 ℝ)
    (E : ∀ y∈O,G y=A (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack y))) :
    ∀ y∈O,normKillingNear G (fun _=>actualGraphAffineTiltedKillingColumn v) y := by
  intro x X
  filter_upwards [Oo.eventually_mem X] with y Y
  intro a b
  let T := actualGraphAffineTiltedKillingColumn v
  have inO : ∀ᶠ s : ℝ in 𝓝 0,normChartLine y T s∈O := by
    have cont : Continuous (normChartLine y T) := continuous_const.add (continuous_id.smul continuous_const)
    have at0 : Tendsto (normChartLine y T) (𝓝 0) (𝓝 y) := by
      simpa [normChartLine] using cont.continuousAt (x:=(0:ℝ)).tendsto
    exact at0.eventually (Oo.eventually_mem Y)
  have eq : (fun s : ℝ=>chartB G (normChartLine y T s) a b)=ᶠ[𝓝 0]
      (fun _=>chartB G y a b) := by
    filter_upwards [inO] with s S
    have eqG : G (normChartLine y T s)=G y := by
      rw [E _ S,E _ Y]
      exact congrArg A (actualGraph_affine_old_spatial_read_is_exactly_constant_on_the_same_written_stationary_line v y s)
    simp only [chartB_eval,eqG]
  have diff : DifferentiableAt ℝ (fun z=>chartB G z a b) y :=
    ((((C y Y).B.differentiableAt (by decide)).clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b))
  have d := norm_chart_line_differentiates (fun z=>chartB G z a b) T diff
  have Q := eq.deriv_eq
  change deriv ((fun z=>chartB G z a b)∘normChartLine y T) 0=
    deriv (fun _ : ℝ=>chartB G y a b) 0 at Q
  rw [d.deriv,deriv_const] at Q
  have P := (C y Y).metric_scalar T a b
  rw [Q] at P
  change chartB G y (normChartNabla G (fun _=>T) y a) b+
      chartB G y a (normChartNabla G (fun _=>T) y b)=0
  have N : fderiv ℝ (fun _ : SpaceTimeModel=>T) y=0 := (hasFDerivAt_const (c:=T) y).fderiv
  simpa only [normChartNabla,N,_root_.zero_apply,zero_add] using P.symm

set_option maxHeartbeats 22000000 in
/-- The same local limit of a genuine tilted jet equation gives
the actual unit normal, actual maximal gauge, zero lapse at the
moving bad root, and a higher bad height along the *same* original
stationary orbit. Its affine tilted coordinates recover the real
orbit and its exact clock, not an arbitrarily chosen curve.
This is the contradiction step in C30R Lemma graphcompact. -/
theorem actualGraph_the_same_written_tilted_limit_and_true_moving_bad_roots_advance_the_original_bad_height
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ→Y→ℝ) (ε : ℕ→ℝ) (ε₀ : ∀ k,0<ε k)
    (i : ℕ→ℕ) (ic : Tendsto i atTop atTop)
    (G : Cov2) (v : SpaceModel) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (V : SpaceTimeModel→SpaceTimeModel) (C : ChartCone G U V)
    (g : ∀ a b,ContDiffOn ℝ ∞ (fun y=>G y a b) U)
    (sym : ∀ y,(G y).transpose=G y) (det : ∀ y∈U,(G y).det<0)
    (conn : ∀ y∈U,MetricConnectionAt G y)
    (dim : Module.finrank ℝ SpaceTimeModel=4)
    (ng : ∀ y∈U,∀ v,(∀ a,chartB G y a v=0)→v=0)
    (A : SpaceModel→Matrix Ix4 Ix4 ℝ)
    (stat : ∀ y∈U,G y=A (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack y)))
    (W : ∀ y∈U,chartB G y (eAxis 0) (eAxis 0)<0)
    (R : ℝ) (R₀ : 0<R) (w : SpaceModel→ℝ)
    (wc : ContDiffOn ℝ ∞ w (ball (0:SpaceModel) R))
    (w₀ : w 0=0)
    (J : MapsTo (actualGraphTiltedRepackImmersion w) (ball (0:SpaceModel) R) U)
    (press : ∀ y∈ball (0:SpaceModel) R,0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y))
    (law : ∀ y∈ball (0:SpaceModel) R,actualGraphTiltedWrittenJetResidual
      (fun a : Ix3=>actualGraphVerticalFrozenJetFlux G a.succ)
      (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay w y) (graphCoreHessian w y)=0)
    (base : SpaceModel→Y) (h : ℝ) (wₐ : ℕ→SpaceModel→ℝ) :
    let X := fun q : ℝ×SpaceModel=>(base (actualGraphAffineTiltedOldSpatialRead v q),h+q.1)
    let j := actualGraphTiltedRepackImmersion w
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w)∘j
    let T : SpaceTimeModel→SpaceTimeModel := fun _=>actualGraphAffineTiltedKillingColumn v
    (∀ y∈ball (0:SpaceModel) R,ContinuousAt X (w y,y)) →
    (∀ y∈ball (0:SpaceModel) R,Tendsto (fun k=>wₐ k y) atTop (𝓝 (w y))) →
    (∀ y∈ball (0:SpaceModel) R,∀ᶠ k in atTop,(X (wₐ k y,y)).2=u (i k) ((X (wₐ k y,y)).1)) →
    (∀ y∈ball (0:SpaceModel) R,∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 y) →
      Tendsto (fun k=>L (i k) ((X (wₐ k (a k),a k)).1)) atTop
        (𝓝 (-chartB G (j y) (n y) (T (j y))))) →
    (∀ y∈ball (0:SpaceModel) R,∀ᶠ k in atTop,0≤L (i k) ((X (wₐ k y,y)).1)) →
    (∃ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun k=>L (i k) ((X (wₐ k (a k),a k)).1)) atTop (𝓝 0)) →
    ∃ h'∈graphZeroLapseHeights u L ε (base 0),h<h' := by
  intro X j n T Xc limit same LL nonneg bad
  let S := ball (0:SpaceModel) R
  let N := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w)
  have P (y : SpaceModel) (Y : y∈S) : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y) := by
    have E : actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y)=
        stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y) := by
      change stationaryGraphPressure G (fun _ i=>horizonWrittenDualVector (fderiv ℝ w y) i)
          (actualAxisRepack.symm (w y,y))=
        stationaryGraphPressure G
          (fun z i=>horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack z).2) i)
          (actualAxisRepack.symm (w y,y))
      simp only [stationaryGraphPressure,actualAxisRepack.apply_symm_apply]
    rw [←E]
    exact press y Y
  obtain ⟨⟨O,Oo,JO,NS⟩,geom⟩ :=
    actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
      G w S U isOpen_ball Uo wc g (fun y _=>sym y) det conn J V C P law
  have jS : ContDiffOn ℝ ∞ j S :=
    actualAxisRepack.symm.contDiff.contDiffOn.comp (wc.prodMk contDiffOn_id) (fun _ _=>mem_univ _)
  have nS : ContDiffOn ℝ ∞ n S := NS.comp jS JO
  let b := R/2
  have b₀ : 0<b := half_pos R₀
  have bs : ball (0:SpaceModel) b⊆S := ball_subset_ball (half_lt_self R₀).le
  have bb : closedBall (0:SpaceModel) b⊆S := closedBall_subset_ball (half_lt_self R₀)
  have wD : ContinuousOn (fderiv ℝ w) S := (wc.fderiv_of_isOpen isOpen_ball (m:=∞) (by simp)).continuousOn
  obtain ⟨M,Mb⟩ := (isCompact_closedBall (0:SpaceModel) b).exists_bound_of_continuousOn (wD.mono bb)
  let p (s : ℝ) := s • actualGraphAffineTiltedKillingColumn v
  have pD (s : ℝ) : HasDerivAt p (T (p s)) s := by
    simpa only [p,T,one_smul] using (hasDerivAt_id' s).smul_const (actualGraphAffineTiltedKillingColumn v)
  have A₀ : (0:SpaceModel)∈S := mem_ball_self R₀
  obtain ⟨a,aL,bL⟩ := bad
  have zq : -graphWrittenPair G j n (T∘j) 0=0 :=
    tendsto_nhds_unique (LL 0 A₀ a aL) bL
  have non (y : SpaceModel) (Y : y∈S) : 0≤ -graphWrittenPair G j n (T∘j) y :=
    isClosed_Ici.mem_of_tendsto (LL y Y (fun _=>y) tendsto_const_nhds) (nonneg y Y)
  have symM (y : SpaceTimeModel) (a b : Ix4) : G y a b=G y b a :=
    congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A b a) (sym y)
  have TK (y : SpaceModel) (Y : y∈S) : normKillingNear G T (j y) :=
    actualGraph_the_same_written_stationary_metric_is_Killing_along_its_real_constant_affine_tilted_column
      G v U Uo conn A stat _ (J Y)
  have vert (y : SpaceModel) (Y : y∈S) : chartB G (j y) (n y) (eAxis 0)≠0 := by
    have W₀ : eAxis (0:Ix4)≠0 := by
      intro E
      have B := W _ (J Y)
      rw [E,map_zero] at B
      exact (lt_irrefl _ B)
    rw [(conn _ (J Y)).symm]
    apply C.pair_ne_zero (J Y) W₀ (W _ (J Y)).le
    have nUnit : chartB G (j y) (n y) (n y)= -1 := (geom y Y).1
    rw [nUnit]
    norm_num
  have clock (s : ℝ) (_ : s∈Icc (-1:ℝ) 1) : X (actualAxisRepack (p s))=(base 0,h+s) := by
    change X (actualAxisRepack (s • actualAxisRepack.symm (1,-v)))=_
    rw [map_smul,actualAxisRepack.apply_symm_apply]
    have key : actualGraphAffineTiltedOldSpatialRead v (s • ((1,-v):ℝ×SpaceModel))=0 := by
      change s • (-v)+(s*1) • v=0
      rw [mul_one,smul_neg,neg_add_cancel]
    change (base (actualGraphAffineTiltedOldSpatialRead v (s • ((1,-v):ℝ×SpaceModel))),h+s*1)=_
    rw [key,mul_one]
  have positive (y : SpaceModel) (Y : y∈S) (a : Tangent) (N : a≠0) :
      0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j y) a := by
    let b : SpaceModel := WithLp.toLp 2 a
    have B : b≠0 := by
      intro z
      apply N
      exact congrArg (fun x : SpaceModel=>x.ofLp) z
    exact (geom y Y).2.2.1 b B
  have origin : actualAxisRepack (p 0)=(0,0) := by
    change actualAxisRepack ((0:ℝ) • actualGraphAffineTiltedKillingColumn v)=(0,0)
    rw [zero_smul,map_zero]
    rfl
  exact actualGraph_same_true_maximal_tilted_limit_and_its_own_exhaustion_subsequence_pay_the_higher_original_bad_height
    u L ε ε₀ i ic G w n T p U Uo b 1 0 (-1) 1 (max 0 M) 0 b₀ zero_lt_one
    (by norm_num) zero_lt_one (le_max_left _ _) le_rfl (fun y Y=>J (bs Y)) dim g symM (fun y Y=>(det y Y).ne) ng
    (wc.mono bs) (nS.mono bs) contDiffOn_const (fun y Y=>TK y (bs Y))
    (fun y Y=>(geom y (bs Y)).2.1) (fun y Y=>(geom y (bs Y)).1)
    (fun y Y=>positive y (bs Y)) (fun y Y=>(geom y (bs Y)).2.2.2)
    zq (fun y Y=>non y (bs Y)) origin w₀
    (fun y Y=>(Mb y (ball_subset_closedBall Y)).trans (le_max_right _ _))
    (fun s _=>pD s) (fun y Y=>vert y (bs Y)) (fun _ _ _ _ _ _=>by simp [actualGraphTiltedRepackDirection,T])
    X (base 0) h clock wₐ (fun y Y=>Xc y (bs Y)) (fun y Y=>limit y (bs Y))
    (fun y Y=>same y (bs Y)) (fun y Y=>LL y (bs Y) (fun _=>y) tendsto_const_nhds)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_written_stationary_metric_is_Killing_along_its_real_constant_affine_tilted_column
#print axioms EMClassification.Tod4.actualGraph_the_same_written_tilted_limit_and_true_moving_bad_roots_advance_the_original_bad_height
