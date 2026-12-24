import TOD6_ACTUAL_REVERSE_STATES_NO_LIMIT
import TOD6_ACTUAL_WRITTEN_FUTURE_LIMIT_R7
import TOD6_ACTUAL_EXP_UNIFORM_RADIUS
import TOD6_HORIZON_NORM_ESCAPE_R3
import NULL_AREA_ACTUAL_LIMIT_PAST_INTEGRAL_STATIONARY

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A stationary return sequence at an actual future horizon point
cannot have convergent actual chart differentials. The small
timelike test is constructed in a common true exponential tube
that lies entirely above the selected end. -/
theorem actual_horizon_return_derivative_no_limit
    {p : M} (hp : p ∈ H.HplusClosed)
    (hI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hP : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p))
    {L : SpaceTimeModel →L[ℝ] SpaceTimeModel} :
    ¬ Tendsto (fun n => fderiv ℝ (H.stationWrite (τ n) p p) (extChartAt STModel p p))
      atTop (𝓝 L) := by
  intro hLim
  let _ : IsManifold STModel 1 M := inferInstance
  let e := extChartAt STModel p
  let z₀ := e p
  let Q := chronoFuture H.g H.timeDirection H.saturatedEnd
  let O := e.target ∩ e.symm ⁻¹' Q
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hzT : z₀ ∈ e.target := e.map_source hpS
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨x,hx,hxq⟩
    have ho := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction x
    exact mem_of_superset (ho.mem_nhds hxq) (fun _ hh => ⟨x,hx,hh⟩)
  have hO : IsOpen O := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hQ
  have hzO : z₀ ∈ O := ⟨hzT,by change e.symm (e p) ∈ Q; rwa [e.left_inv hpS]⟩
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O hO inter_subset_left z₀ hzO
  obtain ⟨r,hr,hRad⟩ := A.product_velocity_radius
  let k₀ := chartForward p p (H.timeDirection p)
  let d := r/(2*(1+‖k₀‖+‖L k₀‖))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdK : d*‖k₀‖ < r := by
    dsimp [d]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [hr,norm_nonneg k₀,norm_nonneg (L k₀),mul_nonneg hr.le (norm_nonneg k₀),
      mul_nonneg hr.le (norm_nonneg (L k₀))]
  have hdL : d*‖L k₀‖ < r := by
    dsimp [d]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [hr,norm_nonneg k₀,norm_nonneg (L k₀),mul_nonneg hr.le (norm_nonneg k₀),
      mul_nonneg hr.le (norm_nonneg (L k₀))]
  let k := d • k₀
  let u : GeodesicState := (z₀,k)
  let v : GeodesicState := (z₀,L k)
  let Pn := fun n => H.flow.eval (τ n) p
  let F := fun n => H.stationWrite (τ n) p p
  let D := fun n => fderiv ℝ (F n) z₀
  let zn := fun n => e (Pn n)
  let kn := fun n => D n k
  let f := fun n => (zn n,kn n)
  have huD : (1,u) ∈ reverseDomain A := by
    refine ⟨zero_lt_one,?_⟩
    change (z₀,(-1:ℝ) • k) ∈ A.domain
    rw [neg_one_smul]
    exact hRad z₀ (by rwa [sub_self,norm_zero]) (-k) (by
      change ‖-(d • k₀)‖ < r
      rwa [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hd])
  have hvD : (1,v) ∈ reverseDomain A := by
    refine ⟨zero_lt_one,?_⟩
    change (z₀,(-1:ℝ) • L k) ∈ A.domain
    rw [neg_one_smul]
    exact hRad z₀ (by rwa [sub_self,norm_zero]) (-L k) (by
      change ‖-(L (d • k₀))‖ < r
      rwa [norm_neg,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd])
  have hState (n : ℕ) : stateMap (F n) u = f n := by
    have hq : F n z₀ = zn n := by
      change e (H.flow.eval (τ n) (e.symm (e p))) = _
      rw [e.left_inv hpS]
    exact Prod.ext hq rfl
  have hPchart : ∀ᶠ n in atTop, Pn n ∈ e.source :=
    hP.eventually ((isOpen_extChartAt_source p).eventually_mem hpS)
  have hfChart : Tendsto zn atTop (𝓝 z₀) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hpS)).tendsto.comp hP
  have hkLim : Tendsto kn atTop (𝓝 (L k)) := (ContinuousLinearMap.apply ℝ SpaceTimeModel k).continuous.continuousAt.tendsto.comp hLim
  have hfLim : Tendsto f atTop (𝓝 v) := hfChart.prodMk_nhds hkLim
  have hp0 : (phaseOut p u).1 = p := e.left_inv hpS
  have hp1 : (phaseOut p v).1 = p := e.left_inv hpS
  have hin (n : ℕ) (hn : Pn n ∈ e.source) :
      phaseOut p (f n) = H.stationaryPhase (τ n) (phaseOut p u) := by
    have hux := phaseIn_out p (z:=u) hzT
    have hp' : (phaseOut p u).1 ∈ e.source := by rw [hp0]; exact hpS
    have hq' : H.flow.eval (τ n) (phaseOut p u).1 ∈ e.source := by rw [hp0]; exact hn
    have h := H.stationaryPhase_chart (τ n) p p hp' hq'
    rw [hux,hState n] at h
    exact (congrArg (phaseOut p) h).trans (phaseOut_in p hq')
  have huV : FutureTimelike H.g H.timeDirection (phaseOut p u).1 (phaseOut p u).2 := by
    have hpV : FutureTimelike H.g H.timeDirection p (d • H.timeDirection p) := by
      have hT := H.timelike_direction p
      constructor
      · simp only [map_smul,smul_apply,smul_eq_mul]
        exact mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg hd hT)
      · simp only [map_smul,smul_apply,smul_eq_mul]
        exact mul_neg_of_pos_of_neg hd hT
    have he : u = phaseIn p (p,d • H.timeDirection p) := by
      apply Prod.ext
      · rfl
      · change d • chartForward p p (H.timeDirection p) = chartForward p p (d • H.timeDirection p)
        rw [map_smul]
    rw [he,phaseOut_in p hpS]
    exact hpV
  let G := chartB (coordTensor H.g p)
  let T := fun y => chartForward p (e.symm y) (H.timeDirection (e.symm y))
  have hOrient : ∀ᶠ n in atTop, G (zn n) (kn n) (T (zn n)) < 0 := by
    filter_upwards [hPchart] with n hn
    have he := H.stationary_futureTimelike (τ n) (phaseOut p u).1 (phaseOut p u).2 huV
    have hev : FutureTimelike H.g H.timeDirection (phaseOut p (f n)).1 (phaseOut p (f n)).2 := by
      rw [hin n hn]
      exact he
    have hBack : mfderiv STModel STModel e.symm (zn n) (T (zn n)) = H.timeDirection (e.symm (zn n)) := by
      have h0 : zn n ∈ e.target := e.map_source hn
      let q := e.symm (zn n)
      have he' : e q = zn n := e.right_inv h0
      change mfderiv STModel STModel e.symm (zn n)
        (chartForward p q (H.timeDirection q)) = H.timeDirection q
      rw [← he']
      exact chartBackward_forward p q (e.map_target h0) _
    rw [show G (zn n) (kn n) (T (zn n)) =
      H.g (e.symm (zn n)) (mfderiv STModel STModel e.symm (zn n) (kn n))
        (H.timeDirection (e.symm (zn n))) from
        (chartB_physical H.g p (zn n) (kn n) (T (zn n))).trans
          (by rw [hBack])]
    exact hev.2
  have hE : ∀ᶠ n in atTop, G (zn n) (kn n) (kn n) = H.flightEnergy (phaseOut p u) := by
    filter_upwards [hPchart] with n hn
    have he : H.flow.eval (τ n) (e.symm z₀) ∈ e.source := by
      change H.flow.eval (τ n) (e.symm (e p)) ∈ _
      rwa [e.left_inv hpS]
    have h := H.stationWrite_metric (τ n) p p hzT he k k
    change G (F n z₀) (D n k) (D n k) = G z₀ k k at h
    have heq : F n z₀ = zn n := congrArg Prod.fst (hState n)
    rw [heq] at h
    exact h.trans (chartB_physical H.g p z₀ k k)
  have hvV : FutureTimelike H.g H.timeDirection (phaseOut p v).1 (phaseOut p v).2 :=
    H.actual_writtenFuture_timelike_limit p hzT hfChart hkLim huV.1 hE hOrient
  have hIn {w : GeodesicState} (h : (1,w) ∈ reverseDomain A) :
      (phaseOut p (A.reverseAt (1,w))).1 ∈ Q := by
    obtain ⟨c,hc,h₀,_⟩ := A.reverseAt_arc h.1 h.2
    have hO' : (c 0).1 ∈ O := (hc 0 (left_mem_Icc.mpr h.1.le)).1
    rw [h₀] at hO'
    exact hO'.2
  have huH : (phaseOut p u).1 ∈ H.HplusClosed := hp0.symm ▸ hp
  have hvH : (phaseOut p v).1 ∈ H.HplusClosed := hp1.symm ▸ hp
  exact H.actual_stationary_reverse_states_no_limit p p A A inter_subset_left inter_subset_left
    huD hvD huH hvH huV.1 huV.2 hvV.1 hvV.2 (hIn huD) (hIn hvD) hτ (hPchart.mono hin) hfLim

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_return_derivative_no_limit
