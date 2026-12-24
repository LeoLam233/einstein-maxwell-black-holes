import C30RTod5TheActualCofinalSharpFillsGiveTheirOwnOriginalCompactPositiveLapseR4
import C30RTod5TheActualPositiveLapsePaysTheNativeRoomR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

/-- Restricting a room to another anchor inside its same open
bottom changes none of the metric, fixed comparison, or data. -/
def C30RTod5SharpCoreComparisonOrbitRoom.same_room_at
    {G : ℝ→Cov2} {t : ℕ→ℝ} {w : ℕ→SpaceModel→ℝ}
    {s : ℝ} {x : SpaceModel} {V : Set SpaceModel} {N : ℕ}
    (R : C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N)
    (y : SpaceModel) (Y : y∈R.V) :
    C30RTod5SharpCoreComparisonOrbitRoom G t w s y V N where
  J := R.J
  V := R.V
  openJ := R.openJ
  openV := R.openV
  sJ := R.sJ
  xV := Y
  sub := R.sub
  σ := R.σ
  v := R.v
  a := R.a
  b := R.b
  c := R.c
  L := R.L
  M := R.M
  δ := R.δ
  a0 := R.a0
  M0 := R.M0
  δ0 := R.δ0
  jet := R.jet
  real := R.real
  stat := R.stat
  time := R.time
  weighted := R.weighted

/-- The genuine late family, after the highest-bad-height step,
has a native slope bound, a true pressure floor and the correct
oriented conormal chamber in a smaller, unchanged original chart.
These prices are exactly those needed by the original R11
compartment; they refer neither to a tilted slope nor to a
coordinate lapse of an unrelated filling. -/
theorem c30rTod5_the_actual_cofinal_sharp_heights_pay_their_own_unrotated_lipschitz_pressure_and_future_conormal_price
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (D : ∀ n,ActualFillingNativeADMAtlas (A n))
    (b : ∀ n,Y n) (u : ∀ n,Y n→ᵇℝ) (r t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (G : ℝ→Cov2) (w : ℕ→SpaceModel→ℝ)
    (C : ∀ n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (P : ∀ n,(D n).pressureAdmissible (r n) (u n))
    (equation : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (D n) (r n) (u n)=0)
    (V : Set SpaceModel) (Vo : IsOpen V) (x : SpaceModel) (N : ℕ)
    (lo hi : ℝ) (height : ∀ n≥N,∀ y∈V,w n y∈Icc lo hi)
    (chart : ∀ n≥N,V⊆((A n).chart (b n)).target)
    (readH : ∀ n≥N,EqOn (w n) (u n∘((A n).chart (b n)).symm) V)
    (readG : ∀ n≥N,∀ h y,y∈V→G (t n) (actualAxisRepack.symm (h,y))=
      (D n).metricAt (r n) (b n) (actualAxisRepack.symm (h,y)))
    (R : C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N) :
    ∃ (ρ : ℝ) (ell : NNReal) (m M : ℝ),0<ρ ∧ 0<m ∧ 0≤M ∧ ball x ρ⊆R.V ∧
      ∀ᶠ n in atTop,LipschitzOnWith ell (w n) (ball x ρ) ∧
      ∀ y∈ball x ρ,
        let p := (actualGraphFullJetDisplay (w n) y).2.2
        p∈closedBall (0:SpaceModel) M ∧
        m≤actualGraphNativeFullJetPressure (G (t n)) (actualGraphFullJetDisplay (w n) y) ∧
        0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>actualAxisRepack.symm (1,R.v) i)) := by
  obtain ⟨d,d0,RV⟩ := Metric.mem_nhds_iff.mp (R.openV.mem_nhds R.xV)
  let ρ := d/2
  have ρp : 0<ρ := half_pos d0
  let K := closedBall x ρ
  have KR : K⊆R.V := (closedBall_subset_ball (half_lt_self d0)).trans RV
  have RV₀ : ball x ρ⊆R.V := ball_subset_closedBall.trans KR
  obtain ⟨k,kN,η,η0,lapse⟩ :=
    c30rTod5_the_actual_cofinal_sharp_fills_pay_a_uniform_lower_bound_for_their_own_original_measured_lapse
      Y A D b u r t s ts G w C P equation V Vo K (isCompact_closedBall _ _) (KR.trans R.sub)
      N lo hi height chart readH readG (fun y Y=>⟨R.same_room_at y (KR Y)⟩)
  let J₀ : Set SpaceTimeModel := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' R.V
  have J₀o : IsOpen J₀ := R.openV.preimage (continuous_snd.comp actualAxisRepack.continuous)
  let Obs := c30rLead14TrueObserverJetConstant R.a R.b R.c R.L
  let B := Real.sqrt (2*(R.b+2*Obs^2))*R.M
  have B0 : 0≤B := mul_nonneg (Real.sqrt_nonneg _) R.M0
  let W := actualAxisRepack.symm ((1:ℝ),R.v)
  have data : ∀ᶠ n in atTop,∀ y∈ball x ρ,
      DifferentiableAt ℝ (w n) y ∧ C30RLead14OneActualOldGraphNormalPrice (G (t n)) (w n) R.v y R.a B R.δ ∧
      let z := c30rLead14OldGraphEvent (w n) y
      η≤ -chartB (G (t n)) z (stationaryGraphNormalCoord (G (t n)) (c30rLead14OldGraphSlope (w n)) z) (eAxis 0) := by
    filter_upwards [eventually_ge_atTop k,ts.eventually (R.openJ.eventually_mem R.sJ)] with n nk nJ
    intro y Y
    have nN : N≤n := kN.trans nk
    let z := actualGraphTiltedRepackImmersion (w n) y
    let g := G (t n)
    have Z : z∈J₀ := by
      change (actualAxisRepack z).2∈R.V
      simpa only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply] using RV₀ Y
    have real (p : SpaceTimeModel) (P₀ : p∈J₀) : (g p).det<0∧(g p).transpose=g p ∧
        ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB g p a b=graphMinkowskiPair (J a) (J b) := by
      simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using
        R.real (t n) nJ (actualAxisRepack p).2 P₀ (actualAxisRepack p).1
    have gs (i j : Ix4) : ContDiffOn ℝ ∞ (fun p=>g p i j) J₀ :=
      (R.jet i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ Z=>⟨nJ,Z⟩)
    have time : chartB g z W W≤ -R.δ^2 ∧ 0<fderiv ℝ R.σ z W := by
      change chartB g (actualAxisRepack.symm (w n y,y)) W W≤ -R.δ^2 ∧
        0<fderiv ℝ R.σ (actualAxisRepack.symm (w n y,y)) W
      exact R.time (t n) nJ y (RV₀ Y) (w n y)
    obtain ⟨S,R₀,angle,far⟩ := R.weighted n nN nJ y (RV₀ Y)
    obtain ⟨wc,P₁⟩ :=
      c30rTod5_each_filled_physical_zero_pays_the_same_uncut_classical_stationary_flux_normal_pressure_and_lapse
        (A n) (D n) (r n) (b n) (u n) (C n) (P n) (equation n)
        V Vo (chart n nN) g (w n) (readH n nN) (readG n nN)
    have yp : y∈V := R.sub (RV₀ Y)
    have sl : actualGraphVerticalPhysicalSlope (w n)=c30rLead14OldGraphSlope (w n) := by
      funext p i
      let x₀ : SpaceModel := (actualAxisRepack p).2
      have S₀ := congrFun (c30rLead14_true_tilted_written_slope_at_the_graph (w n) x₀) i
      change horizonWrittenDualVector (fderiv ℝ (w n)
        (actualAxisRepack (c30rLead14OldGraphEvent (w n) x₀)).2) i=
        fderiv ℝ (w n) x₀ (endUnitAxis i) at S₀
      change horizonWrittenDualVector (fderiv ℝ (w n) x₀) i=fderiv ℝ (w n) x₀ (endUnitAxis i)
      simpa only [c30rLead14OldGraphEvent,ContinuousLinearEquiv.apply_symm_apply] using S₀
    have rz : actualGraphTiltedRepackImmersion (w n) y=c30rLead14OldGraphEvent (w n) y := rfl
    refine ⟨(wc.contDiffAt (Vo.mem_nhds yp)).differentiableAt (by simp),?_,?_⟩
    · exact c30rTod5_the_actual_fixed_sharp_observer_reserve_pays_the_same_finite_graphs_native_tilted_price
        g R.σ (w n) R.v y J₀ J₀o gs
        (fun p H=>isUnit_iff_ne_zero.mpr (real p H).1.ne)
        R.a R.b R.c R.L R.M R.δ R.M0 R.δ0 Z S R₀ (real z Z).2.1
        (by simpa only [sl,rz] using (P₁ y yp).1) (real z Z).2.2 time.1 time.2
        (by simpa only [sl,rz] using angle) (by simpa only [sl,rz] using far)
    · simpa only [sl,rz] using (lapse n nk y (ball_subset_closedBall Y)).le
  obtain ⟨ell,m,M,mp,M0,tail⟩ :=
    c30rTod5_one_true_old_normal_book_and_a_positive_stationary_lapse_pay_the_unchanged_chart
      (G∘t) w R.v x ρ R.a B R.δ η ρp R.a0 B0 R.δ0 η0 data
  exact ⟨ρ,ell,m,M,ρp,mp,M0,RV₀,tail⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_cofinal_sharp_heights_pay_their_own_unrotated_lipschitz_pressure_and_future_conormal_price
