import integration_tod3.RestActualFlatOriginalParallelNormal
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! In the original zero-mass normal leaves, conserved physical
geodesic energy and contraction with the parallel normal fix the
true time velocity and tangential h-speed. These are genuine
affine-geodesic jets and apply to all causal types. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_geodesic_parallel_normal_pairing_jet
    {G : Cov2} {O : Set SpaceTimeModel} {I : Set ℝ} {c : ℝ→GeodesicState}
    (arc : TrueGeodesicArc G O c I) (hg : RegularWrittenMetric G O)
    (n : SpaceTimeModel→SpaceTimeModel) {t : ℝ} (ht : t∈I)
    (M : MetricConnectionAt G (c t).1) (nC : DifferentiableAt ℝ n (c t).1)
    (parallel : chartCovariantVectorSlot G n (c t).1=0) :
    HasDerivAt (fun r=>chartB G (c r).1 (n (c r).1) (c r).2) 0 t := by
  let z := (c t).1
  let v := (c t).2
  let w := n z
  have dX := nC.hasFDerivAt.comp_hasDerivAt_of_eq t (arc.position_jet ht) rfl
  have P := arc.pairing_jet hg ht dX
  have E := M.compat.self_of_nhds w v v
  rw [chart_metric_diff_eq (hg z (arc t ht).1).1 (M.B.differentiableAt (by norm_num))] at E
  rw [M.symm v (chartGamma G z w v),M.torsion w v] at E
  have J : fderiv ℝ n z v+chartGamma G z v w=0 := by
    have T := congrArg (fun L : SpaceTimeModel→L[ℝ]SpaceTimeModel=> L v) parallel
    exact T
  have B : chartB G z (fderiv ℝ n z v) v+chartB G z (chartGamma G z v w) v=0 := by
    rw [←_root_.add_apply,←map_add,J,map_zero,_root_.zero_apply]
  have Q : chartDB G z w v v/2+chartB G z (fderiv ℝ n z v) v=0 := by linarith only [E,B]
  exact Q ▸ P

theorem rest_mass_actual_geodesic_time_velocity_jet_in_parallel_unit_lapse
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    {I : Set ℝ} {c : ℝ→GeodesicState}
    (arc : TrueGeodesicArc W.metric U c I) {t : ℝ} (ht : t∈I)
    (N1 : ∀ z∈U,W.lapse z=1)
    (P : ∀ z∈U,chartCovariantVectorSlot W.metric W.normal z=0) :
    HasDerivAt (fun r=>(c r).2 0) 0 t := by
  have H (z : SpaceTimeModel) (hz : z∈U) : MetricJetAt W.metric z :=
    fun i j=>(((W.metricC i j) z hz).contDiffAt (W.O.mem_nhds hz)).differentiableAt (by simp)
  have reg : RegularWrittenMetric W.metric U :=
    fun z hz=>⟨H z hz,(W.neg z hz).ne,(W.connection z hz).symm⟩
  have hz := (arc t ht).1
  have nc := ((W.normalC (c t).1 hz).contDiffAt (W.O.mem_nhds hz)).differentiableAt (by simp)
  have J := rest_mass_actual_geodesic_parallel_normal_pairing_jet arc reg W.normal ht
    (W.connection (c t).1 hz) nc (P (c t).1 hz)
  have ev : ∀ᶠ r in 𝓝 t,(c r).1∈U :=
    (arc.position_jet ht).continuousAt.eventually (W.O.mem_nhds hz)
  have F : (fun r=>chartB W.metric (c r).1 (W.normal (c r).1) (c r).2)=ᶠ[𝓝 t]
      (fun r=> -((c r).2 0)) := ev.mono (fun r hr=>by
    change chartB W.metric (c r).1 (W.normal (c r).1) (c r).2= -((c r).2 0)
    rw [rest_mass_foliation_normal_covector_reads_time W.metric W.normal W.lapse
      (c r).1 (c r).2 (W.lower (c r).1 hr),N1 _ hr,neg_mul,one_mul])
  have K := (J.congr_of_eventuallyEq F.symm).neg
  have E : -(fun r : ℝ=> -((c r).2 0))=(fun r=>(c r).2 0) := by
    funext r
    change -(-((c r).2 0))=(c r).2 0
    exact neg_neg _
  rw [E,neg_zero] at K
  exact K

theorem rest_mass_actual_parallel_geodesic_time_and_energy_are_constant
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    {a b : ℝ} {c : ℝ→GeodesicState}
    (arc : TrueGeodesicArc W.metric U c (Icc a b))
    (N1 : ∀ z∈U,W.lapse z=1)
    (P : ∀ z∈U,chartCovariantVectorSlot W.metric W.normal z=0) :
    ∀ t∈Icc a b,(c t).2 0=(c a).2 0 ∧
      chartB W.metric (c t).1 (c t).2 (c t).2=chartB W.metric (c a).1 (c a).2 (c a).2 := by
  have H (z : SpaceTimeModel) (hz : z∈U) : MetricJetAt W.metric z :=
    fun i j=>(((W.metricC i j) z hz).contDiffAt (W.O.mem_nhds hz)).differentiableAt (by simp)
  have reg : RegularWrittenMetric W.metric U :=
    fun z hz=>⟨H z hz,(W.neg z hz).ne,(W.connection z hz).symm⟩
  have const (f : ℝ→ℝ) (F : ∀ t∈Icc a b,HasDerivAt f 0 t) :
      ∀ t∈Icc a b,f t=f a := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [←h]
    have hF (s : ℝ) (hs : s∈Icc a t) : HasDerivAt f 0 s := F s ⟨hs.1,hs.2.trans ht.2⟩
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f h
      (fun s hs=>(hF s hs).continuousAt.continuousWithinAt)
      (fun s hs=>(hF s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    rw [(hF s (Ioo_subset_Icc_self hs)).deriv] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h.ne'))
  intro t ht
  exact ⟨const (fun r=>(c r).2 0)
    (fun r hr=>rest_mass_actual_geodesic_time_velocity_jet_in_parallel_unit_lapse W arc hr N1 P) t ht,
    const (fun r=>chartB W.metric (c r).1 (c r).2 (c r).2) (fun r hr=>arc.energy_jet reg hr) t ht⟩

#print axioms rest_mass_actual_geodesic_parallel_normal_pairing_jet
#print axioms rest_mass_actual_geodesic_time_velocity_jet_in_parallel_unit_lapse
#print axioms rest_mass_actual_parallel_geodesic_time_and_energy_are_constant
end
end EMClassification.Tod3.RestHarmonic
