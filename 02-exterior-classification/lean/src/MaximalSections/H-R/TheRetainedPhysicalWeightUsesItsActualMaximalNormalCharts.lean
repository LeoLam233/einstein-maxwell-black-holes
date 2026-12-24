import C30RTod5WeightedAngleOnOneActualRetainedCompactPieceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap MeasureTheory Topology
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- A positive part of the actual maximal sheet, in its very own
normal chart, pays all three clock and tilt line jets for the
weighted estimate on a true compact piece. The artificial boundary
may lie where the clock barrier itself is negative. -/
theorem c30rTod5_one_actual_normal_chart_pays_the_positive_retained_weight_lines
    {Y : Type*} [TopologicalSpace Y] (sig v : Y→ℝ) (y : Y)
    (a b C L : ℝ) (Vp : ∀ p,1≤v p) (pos : 0<sig y)
    (R : C30RLead14OriginalWeightChart sig v y a b C L) :
    Nonempty (C30RTod5RetainedWeightLinePrice sig v y (L^((1/2):ℝ))
      (c30rLead14OriginalWeightedConstant a b C L)) := by
  let a₀ := L^((1/2):ℝ)
  let E := c30rLead14OriginalWeightedConstant a b C L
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
  obtain ⟨q,I,α',Io,I0,lower,lines,Jg,Jl,Jv⟩ :=
    c30rLead14_native_maximum_prices_use_the_same_graph_chart sig v a₀ E Vp y φ 0 z U Uo o φ0
      cφ SC VC α al grad clockLap angleLap
  have ap (i : Ix3) : ∀ᶠ t in 𝓝 (0:ℝ),0<sig (q i t) := by
    have C₀ : ContinuousAt (sig∘q i) 0 := ((lines i).2.2.1.contDiffAt (Io.mem_nhds I0)).continuousAt
    have P₀ : (sig∘q i) 0∈Ioi (0:ℝ) := by
      change 0<sig (q i 0)
      rw [(lines i).1]
      exact pos
    exact C₀.tendsto.eventually (isOpen_Ioi.mem_nhds P₀)
  have H : {t : ℝ | t∈I ∧ ∀ i : Ix3,0<sig (q i t)}∈𝓝 (0:ℝ) :=
    (Io.eventually_mem I0).and (Filter.eventually_all.mpr ap)
  obtain ⟨W,sub,Wo,W0⟩ := mem_nhds_iff.mp H
  refine ⟨⟨q,W,Wo,W0,α',lower,?_,fun i t T=>(sub T).2 i,Jg,Jl,Jv⟩⟩
  intro i
  have P := lines i
  exact ⟨P.1,P.2.1,P.2.2.1.mono (fun _ T=>(sub T).1),
    P.2.2.2.mono (fun _ T=>(sub T).1)⟩

/-- The actual spatial normal-chart prices and the existing
boundary estimate of the SAME maximal section give one bound
throughout the retained true compact piece. Applies both to the
compact interior and to the annular barriers; it does not assume
anything about angles across a discarded interpolation band. -/
theorem c30rTod5_the_true_maximal_section_reuses_its_own_physical_boundary_angle_on_any_retained_compact_piece
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (Kc : IsCompact K)
    (sig v : Y→ℝ) (S : Continuous sig) (V : ContinuousOn v K)
    (a b C L B μ δ b₀ : ℝ) (a0 : 0≤a) (b0 : 0≤b) (C0 : 0≤C) (L0 : 0<L)
    (μ0 : 8≤μ) (δP : 0<δ) (bound : 1≤b₀)
    (fixed : c30rLead14OriginalWeightedConstant a b C L*(B^2+B)<(3/32)*μ*(L^((1/2):ℝ))^2)
    (Sp : ∀ y∈K,sig y≤B) (Vp : ∀ y,1≤v y)
    (side : ∀ x∈K\interior K,0<sig x→v x≤b₀)
    (charts : ∀ x∈interior K,0<sig x→Nonempty (C30RLead14OriginalWeightChart sig v x a b C L)) :
    ∀ y∈K,δ≤sig y→v y≤Real.exp (Real.log (max 2 b₀)+μ*(Real.log B-Real.log δ)) := by
  apply c30rTod5_one_retained_compact_piece_keeps_the_weighted_angle_from_its_own_boundary_and_native_interior
    K Kc sig v S V (L^((1/2):ℝ)) B (c30rLead14OriginalWeightedConstant a b C L) μ δ b₀
    (Real.rpow_pos_of_pos L0 _) (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L a0 b0 C0 L0)
    μ0 δP bound fixed Sp (fun x _=>Vp x) side
  intro x X hx
  obtain ⟨R⟩ := charts x X hx
  exact c30rTod5_one_actual_normal_chart_pays_the_positive_retained_weight_lines sig v x a b C L Vp hx R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_maximal_section_reuses_its_own_physical_boundary_angle_on_any_retained_compact_piece
