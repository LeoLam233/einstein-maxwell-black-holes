import C30RLead14CompactWeightedR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The weight can be chosen once from the common real data before any
graph is picked. This fixed choice, rather than an existential varying
with the graph, is what the compact maximal-limit argument uses. -/
theorem c30rTod5_actual_weighted_angle_bound_at_one_fixed_exponent
    {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    (sig v : X→ℝ) (sigc : Continuous sig) (vc : Continuous v)
    (a₀ B C μ : ℝ) (aP : 0<a₀) (CP : 0≤C) (μ₀ : 8≤μ)
    (chosen : C*(B^2+B)<(3/32)*μ*a₀^2)
    (sigP : ∀ x,1≤sig x∧sig x≤B) (vP : ∀ x,1≤v x)
    (price : ∀ x,∃ (q : Ix3→ℝ→X) (I : Set ℝ) (a : ℝ),IsOpen I∧(0:ℝ)∈I∧a₀≤a∧
      (∀ i,q i 0=x∧ContinuousAt (q i) 0∧
        ContDiffOn ℝ 2 (sig∘q i) I∧ContDiffOn ℝ 2 ((Real.log∘v)∘q i) I)∧
      (∑ i : Ix3,(deriv (sig∘q i) 0)^2)=a^2*((v x)^2-1)∧
      -(C*(v x)^2)≤(∑ i : Ix3,deriv (deriv (sig∘q i)) 0)∧
      (1/4)*(∑ i : Ix3,(deriv ((Real.log∘v)∘q i) 0)^2)-C*(v x)^2≤
        ∑ i : Ix3,deriv (deriv ((Real.log∘v)∘q i)) 0) :
    ∀ x,v x≤Real.exp (Real.log 2+μ*Real.log B) := by
  let f := fun x=>Real.log (v x)+μ*Real.log (sig x)
  have fC : Continuous f := (vc.log (fun x=>(zero_lt_one.trans_le (vP x)).ne')).add
    (continuous_const.mul (sigc.log (fun x=>(zero_lt_one.trans_le (sigP x).1).ne')))
  obtain ⟨x,_,M⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set X).Nonempty)
    fC.continuousOn
  obtain ⟨q,I,a,IO,i₀,aL,Q,grad,lap,logLap⟩ := price x
  have localMax (i : Ix3) :
      IsLocalMax (fun t=>((Real.log∘v)∘q i) t+μ*Real.log ((sig∘q i) t)) 0 := by
    apply Eventually.of_forall
    intro t
    change f (q i t)≤f (q i 0)
    rw [(Q i).1]
    exact M (mem_univ _)
  have cap : v x≤2 :=
    actualGraph_the_weighted_angle_cap_follows_from_the_same_three_original_line_jets_at_its_native_maximum
      (fun i=>(Real.log∘v)∘q i) (fun i=>sig∘q i) I IO i₀
      (fun i=>(Q i).2.2.2) (fun i=>(Q i).2.2.1)
      (fun i t _=>zero_lt_one.trans_le (sigP (q i t)).1) μ (sig x) a a₀ B C (v x)
      μ₀ (zero_lt_one.trans_le (sigP x).1) (sigP x).2 aP aL CP chosen
      (fun i=>by change sig (q i 0)=sig x; rw [(Q i).1]) localMax grad lap logLap
  intro y
  have v₀ : 0<v y := zero_lt_one.trans_le (vP y)
  have zlog : 0≤Real.log (sig y) := Real.log_nonneg (sigP y).1
  have vL : Real.log (v x)≤Real.log 2 := Real.log_le_log (zero_lt_one.trans_le (vP x)) cap
  have bL : Real.log (sig x)≤Real.log B :=
    Real.log_le_log (zero_lt_one.trans_le (sigP x).1) (sigP x).2
  have F := M (mem_univ y)
  change Real.log (v y)+μ*Real.log (sig y)≤Real.log (v x)+μ*Real.log (sig x) at F
  have U : Real.log (v y)≤Real.log 2+μ*Real.log B :=
    (le_add_of_nonneg_right (mul_nonneg (by linarith only [μ₀]) zlog)).trans
      (F.trans (add_le_add vL (mul_le_mul_of_nonneg_left bL (by linarith only [μ₀]))))
  have J := Real.exp_le_exp.mpr U
  rwa [Real.exp_log v₀] at J


set_option maxHeartbeats 0 in
set_option maxRecDepth 3200 in
theorem c30rTod5_actual_compact_maximal_graph_uses_one_prechosen_exponent_for_uniform_angles
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (sig v : Y→ℝ) (S : Continuous sig) (V : Continuous v)
    (a b C L B μ : ℝ) (a0 : 0≤a) (b0 : 0≤b) (C0 : 0≤C) (L0 : 0<L) (μ0 : 8≤μ)
    (fixed : c30rLead14OriginalWeightedConstant a b C L*(B^2+B)<(3/32)*μ*(L^((1/2):ℝ))^2)
    (Sp : ∀ y,1≤sig y∧sig y≤B) (Vp : ∀ y,1≤v y)
    (charts : ∀ y,Nonempty (C30RLead14OriginalWeightChart sig v y a b C L)) :
    ∀ y,v y≤Real.exp (Real.log 2+μ*Real.log B) := by
  let a₀ := L^((1/2):ℝ)
  let E := c30rLead14OriginalWeightedConstant a b C L
  apply c30rTod5_actual_weighted_angle_bound_at_one_fixed_exponent
    sig v S V a₀ B E μ (Real.rpow_pos_of_pos L0 _)
    (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a0 b0 C0 L0) μ0 fixed Sp Vp
  intro y
  obtain ⟨R⟩ := charts y
  obtain ⟨F,U,Uo,o,F0,Fu,Fs,h0,h1,hS,hd,jc,nc,geometry⟩ :=
    c30rLead14_same_actual_maximal_immersion_admits_a_real_normal_chart R.G R.j R.n R.x R.U R.Uo R.xU
      R.W R.jW R.smoothBil R.jSmooth R.nSmooth R.hNondet R.geom R.hPositive
  let j := R.j∘F
  let n := R.n∘F
  let φ := R.chart∘F
  let obs := graphActualTemporalObserver R.G R.σ
  let f := actualWrittenGraphAngle R.G j n (obs∘j)
  have j0 : j 0=R.j R.x := congrArg R.j F0
  have n0 : n 0=R.n R.x := congrArg R.n F0
  have φ0 : φ 0=y := by change R.chart (F 0)=y; rw [F0,R.atPoint]
  have cφ : ContinuousAt φ 0 := R.continuous.comp_of_eq (Fs.continuous.continuousAt) F0
  have wp : j 0∈R.W := R.jW (Fu o)
  have maps : MapsTo j U R.W := fun _ Y=>R.jW (Fu Y)
  have sc : ContDiffAt ℝ 3 R.σ (j 0) := R.smoothClock.contDiffAt (R.Wo.mem_nhds wp)
  have sameClock : EqOn (sig∘φ) (R.σ∘j) U := fun z Z=>R.clock (Fu Z)
  have sameAngle : EqOn (v∘φ) f U := fun z Z=>R.angle (Fu Z)
  have f0 : f 0=v y := (sameAngle o).symm.trans (congrArg v φ0)
  have cs : ContDiffOn ℝ 2 (R.σ∘j) U := (R.smoothClock.of_le (by norm_num)).comp
    (jc.of_le (by simp)) maps
  have vS : ContDiffOn ℝ 2 obs R.W :=
    c30rLead14_actual_clock_observer_is_smooth_where_temporal R.G R.σ R.W R.Wo
      R.smoothG R.nondet R.smoothClock R.isTemporal
  have cg : ContDiffOn ℝ 2 f U := by
    change ContDiffOn ℝ 2 (fun z=> -chartB R.G (j z) (n z) (obs (j z))) U
    exact (((((R.smoothBil.of_le (by simp)).comp (jc.of_le (by simp)) maps).clm_apply
      (nc.of_le (by simp))).clm_apply (vS.comp (jc.of_le (by simp)) maps))).neg
  have SC : ContDiffOn ℝ 2 (sig∘φ) U := cs.congr (fun z Z=>sameClock Z)
  have VC : ContDiffOn ℝ 2 (v∘φ) U := cg.congr (fun z Z=>sameAngle Z)
  have fv : 0< -chartB R.G (j 0) (n 0) (obs (j 0)) := by rw [j0,n0]; exact R.future
  have near : ∀ᶠ p in 𝓝 (j 0),MetricConnectionAt R.G p := by rw [j0]; exact R.metricNear
  have lor : ∀ A B,chartB R.G (j 0) A B=graphMinkowskiPair (R.frame A) (R.frame B) := by
    rw [j0]; exact R.lorentz
  have sym : (R.G (j 0)).transpose=R.G (j 0) := by rw [j0]; exact R.symm
  have P : C30RLead14OriginalWeightedReserve R.G R.σ (j 0) a b C L := by rw [j0]; exact R.reserve
  let z (i : Ix3) := endUnitAxis i
  let α := (graphActualClockSquare R.G R.σ (j 0))^((1/2):ℝ)
  obtain ⟨al,_,g,sl,vl⟩ := c30rLead14_true_normal_weighted_jets_from_the_paper_original_reserve
    R.G R.σ j n 0 U Uo o R.W R.Wo wp R.smoothG R.nondet h0 h1 hS hd jc nc sc near
    geometry R.frame lor sym fv a b C L P
  have cs' : (sig∘φ)=ᶠ[𝓝 (0:SpaceModel)] (R.σ∘j) :=
    (show ∀ᶠ t in 𝓝 (0:SpaceModel),t∈U from Uo.mem_nhds o).mono (fun t T=>sameClock T)
  have logEq : EqOn ((Real.log∘v)∘φ) (fun t=>Real.log (f t)) U :=
    fun t T=>congrArg Real.log (sameAngle T)
  have vg' (i : Ix3) : (fun t=>fderiv ℝ ((Real.log∘v)∘φ) t (z i))=ᶠ[𝓝 (0:SpaceModel)]
      (fun t=>fderiv ℝ (fun y=>Real.log (f y)) t (z i)) := by
    filter_upwards [Uo.eventually_mem o] with t T
    have k : ((Real.log∘v)∘φ)=ᶠ[𝓝 t] (fun t=>Real.log (f t)) :=
      (Uo.eventually_mem T).mono (fun q Q=>logEq Q)
    rw [k.fderiv_eq]
  have sg' (i : Ix3) : (fun t=>fderiv ℝ (sig∘φ) t (z i))=ᶠ[𝓝 (0:SpaceModel)]
      (fun t=>fderiv ℝ (R.σ∘j) t (z i)) := by
    filter_upwards [Uo.eventually_mem o] with t T
    have k : (sig∘φ)=ᶠ[𝓝 t] (R.σ∘j) := (Uo.eventually_mem T).mono (fun q Q=>sameClock Q)
    rw [k.fderiv_eq]
  have grad : (∑ i : Ix3,(fderiv ℝ (sig∘φ) 0 (z i))^2)=α^2*((v y)^2-1) := by
    rw [cs'.fderiv_eq,←f0]
    exact g
  have clockLap : -(E*(v y)^2)≤∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ (sig∘φ) t (z i)) 0 (z i) := by
    have e : (∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ (sig∘φ) t (z i)) 0 (z i))=
        ∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ (R.σ∘j) t (z i)) 0 (z i) :=
      Finset.sum_congr rfl (fun i _=>congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (z i)) (sg' i).fderiv_eq)
    rw [e,←f0]; exact sl
  have angleLap : (1/4)*(∑ i : Ix3,(fderiv ℝ ((Real.log∘v)∘φ) 0 (z i))^2)-E*(v y)^2≤
        ∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ ((Real.log∘v)∘φ) t (z i)) 0 (z i) := by
    have e₁ : (∑ i : Ix3,(fderiv ℝ ((Real.log∘v)∘φ) 0 (z i))^2)=
        ∑ i : Ix3,(fderiv ℝ (fun t=>Real.log (f t)) 0 (z i))^2 :=
      Finset.sum_congr rfl (fun i _=>congrArg (fun a : ℝ=>a^2) (vg' i).self_of_nhds)
    have e₂ : (∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ ((Real.log∘v)∘φ) t (z i)) 0 (z i))=
        ∑ i : Ix3,fderiv ℝ (fun t=>fderiv ℝ (fun p=>Real.log (f p)) t (z i)) 0 (z i) :=
      Finset.sum_congr rfl (fun i _=>congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (z i)) (vg' i).fderiv_eq)
    rw [e₁,e₂,←f0]; exact vl
  exact c30rLead14_native_maximum_prices_use_the_same_graph_chart sig v a₀ E Vp y φ 0 z U Uo o φ0
    cφ SC VC α al grad clockLap angleLap


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_actual_compact_maximal_graph_uses_one_prechosen_exponent_for_uniform_angles
