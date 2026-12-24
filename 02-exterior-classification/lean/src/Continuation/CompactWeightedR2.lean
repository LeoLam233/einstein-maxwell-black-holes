import C30RLead14RealNormalChartR4
import C30RLead14WeightedReservePoint
import C30RLead14WeightedLinesR2
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The observer used in the maximum test is the one obtained by
raising and normalizing the same smooth original temporal function. -/
theorem c30rLead14_actual_clock_observer_is_smooth_where_temporal
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (Gg : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (Gi : ∀ y∈O,IsUnit (G y).det)
    (S : ContDiffOn ℝ 3 σ O)
    (Q : ∀ y∈O,0<graphActualClockSquare G σ y) :
    ContDiffOn ℝ 2 (graphActualTemporalObserver G σ) O := by
  intro x X
  have N := Oo.mem_nhds X
  have ds (i : Ix4) : ContDiffAt ℝ 2 (fun y=>graphActualClockCovector σ y i) x :=
    actualGraph_clock_covector_smooth_two σ x (S.contDiffAt N) i
  have c (i l : Ix4) : ContDiffAt ℝ 2 (fun y=>(G y)⁻¹ i l) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O G Gg (fun y Y=>(Gi y Y).ne_zero) i l).contDiffAt N
      ).of_le (by simp)
  have L (i : Ix4) : ContDiffAt ℝ 2 (fun y=>graphActualClockGradient G σ y i) x := by
    change ContDiffAt ℝ 2 (fun y=>∑ l : Ix4,(G y)⁻¹ i l*graphActualClockCovector σ y l) x
    exact ContDiffAt.sum (fun l _=>(c i l).mul (ds l))
  have q : ContDiffAt ℝ 2 (graphActualClockSquare G σ) x := by
    unfold graphActualClockSquare
    exact (ContDiffAt.sum (fun i _=>(ds i).mul (L i))).neg
  have pow : ContDiffAt ℝ 2 (fun y=>(graphActualClockSquare G σ y)^(-(1/2):ℝ)) x :=
    (Real.contDiffAt_rpow_const_of_ne (p:=(-(1/2):ℝ)) (Q x X).ne').comp x q
  apply ContDiffAt.contDiffWithinAt
  apply (contDiffAt_piLp 2).2
  intro i
  change ContDiffAt ℝ 2 (fun y=> (-(graphActualClockSquare G σ y)^(-(1/2):ℝ))*graphActualClockGradient G σ y i) x
  exact pow.neg.mul (L i)

/-- The actual chart of the compact graph and its ambient Minkowski
frame at one original point. The scalar weights are the restrictions
of the same clock and same orientation. -/
structure C30RLead14OriginalWeightChart {Y : Type*} [TopologicalSpace Y]
    (sig v : Y→ℝ) (point : Y) (a b C L : ℝ) where
  U : Set SpaceModel
  Uo : IsOpen U
  x : SpaceModel
  xU : x∈U
  chart : SpaceModel→Y
  atPoint : chart x=point
  continuous : ContinuousAt chart x
  G : Cov2
  σ : SpaceTimeModel→ℝ
  j : SpaceModel→SpaceTimeModel
  n : SpaceModel→SpaceTimeModel
  W : Set SpaceTimeModel
  Wo : IsOpen W
  jW : MapsTo j U W
  smoothG : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) W
  smoothBil : ContDiffOn ℝ ∞ (chartB G) W
  nondet : ∀ y∈W,IsUnit (G y).det
  smoothClock : ContDiffOn ℝ 3 σ W
  isTemporal : ∀ y∈W,0<graphActualClockSquare G σ y
  jSmooth : ContDiffOn ℝ ∞ j U
  nSmooth : ContDiffOn ℝ ∞ n U
  hPositive : ∀ r : Tangent,r≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) r
  hNondet : ∀ y∈U,IsUnit (actualGraphImmersionNativeH G j y).det
  metricNear : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y
  geom : ∀ y∈U,MetricJetAt G (j y) ∧ MetricConnectionAt G (j y) ∧
    (∀ v,(∀ w,chartB G (j y) w v=0)→v=0) ∧
    (∀ b,chartB G (j y) (n y) (fderiv ℝ j y b)=0)∧
    chartB G (j y) (n y) (n y)= -1 ∧ actualGraphImmersionMaximalGauge G j n y=0
  frame : SpaceTimeModel≃L[ℝ]SpaceTimeModel
  lorentz : ∀ A B,chartB G (j x) A B=graphMinkowskiPair (frame A) (frame B)
  symm : (G (j x)).transpose=G (j x)
  future : 0< -chartB G (j x) (n x) (graphActualTemporalObserver G σ (j x))
  reserve : C30RLead14OriginalWeightedReserve G σ (j x) a b C L
  clock : EqOn (sig∘chart) (σ∘j) U
  angle : EqOn (v∘chart) (actualWrittenGraphAngle G j n ((graphActualTemporalObserver G σ)∘j)) U

set_option maxHeartbeats 0 in
set_option maxRecDepth 3200 in
theorem c30rLead14_real_weighted_maximum_uses_the_original_compact_graph_and_its_clock
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (sig v : Y→ℝ) (S : Continuous sig) (V : Continuous v)
    (a b C L B : ℝ) (a0 : 0≤a) (b0 : 0≤b) (C0 : 0≤C) (L0 : 0<L) (B0 : 0≤B)
    (Sp : ∀ y,1≤sig y∧sig y≤B) (Vp : ∀ y,1≤v y)
    (charts : ∀ y,Nonempty (C30RLead14OriginalWeightChart sig v y a b C L)) :
    ∃ μ≥8,∀ y,v y≤Real.exp (Real.log 2+μ*Real.log B) := by
  let a₀ := L^((1/2):ℝ)
  let E := c30rLead14OriginalWeightedConstant a b C L
  apply actualGraph_whole_compact_filling_has_one_uniform_angle_bound_from_its_real_buffered_temporal_prices
    sig v S V a₀ B E (Real.rpow_pos_of_pos L0 _) B0
    (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a0 b0 C0 L0) Sp Vp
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

#print axioms EMClassification.Tod4.c30rLead14_actual_clock_observer_is_smooth_where_temporal
#print axioms EMClassification.Tod4.c30rLead14_real_weighted_maximum_uses_the_original_compact_graph_and_its_clock
