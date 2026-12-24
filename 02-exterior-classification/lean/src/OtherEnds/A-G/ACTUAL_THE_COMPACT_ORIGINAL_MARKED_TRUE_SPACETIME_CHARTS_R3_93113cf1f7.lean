import TOD6_OTHER_END_ACTUAL_WITH_THE_ACTUAL_RADIAL_FLIGHTS_AND_THE_TRUE_FRAME_ODE_IN_ANY_ONE_FIXED_GRAPH_CHART_THE_TRANSPORTED_NULL_HAS_THE_PHYSICAL_NONAFFINITY_OF_ITS_OWN_BASE_EVERYWHERE_ALONG_THE_CLOSED_RAY_R2
import TOD6_OTHER_END_ACTUAL_ONE_FINITE_COVER_BY_REAL_HORIZON_GRAPH_ROOMS_PAYS_BOTH_NATIVE_CLOSED_RADIAL_FLIGHTS_AND_OPEN_AMBIENT_FIRST_PAIR_TWO_JETS_ON_EACH_ENTIRE_DISPLACED_DISK_FOR_ALL_NEARBY_MARKS_R3
import TOD6_OTHER_END_ACTUAL_THE_AMBIENT_RADIAL_PAIR_JET_PULLS_BACK_THROUGH_THE_REAL_MARKED_ODE_TO_BOTH_PHYSICAL_TIME_AND_RADIUS_JETS_IN_THE_SAME_ORIGINAL_CHART_AT_ANY_DISPLACEMENT_R3
import TOD6_OTHER_END_ACTUAL_THE_SAME_STRICTLY_POSITIVE_PHYSICAL_DISK_CLOCK_OF_A_COMPACT_FRAME_FAMILY_CONTROLS_THE_GENUINE_TIME_DERIVATIVE_AT_EVERY_REAL_TIME_WITH_THE_ORIGINAL_RADIUS_UNCHANGED_R3
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7100
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

def ClassificationInput.OwnsUniformFiniteChartRadialRate
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (lam:(q:M)→TVec q→L[ℝ]ℝ) : Prop :=
  ∃ I:Finset P,∃ δ>0,∀ y:P,∃ x∈I,∀ a:ℝ×ℝ,‖a‖<δ →
    let p:=γ x 0
    let e:=extChartAt STModel p
    let w:=fun t:ℝ => a.1 • E y 0 t+a.2 • E y 1 t
    let F:=fun q:ℝ×ℝ => H.actualExpBase (γ y q.1,q.2 • w q.1)
    let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ y q.1,q.2 • w q.1),L (γ y q.1))).2
    let J:=fun q:ℝ×ℝ => e (F q)
    let V:=fun q:ℝ×ℝ => chartForward p (F q) (K q)
    let κ:=H.realOrdinaryKappaRead lam p (γ y 0) (L (γ y 0))
    ∀ r∈Icc (0:ℝ) 1,F (0,r)∈e.source ∧ ContDiffAt ℝ (1+1) J (0,r) ∧ ContDiffAt ℝ (1+1) V (0,r) ∧
      normCutPullNabla (coordTensor H.g p) J V (0,r) (1,0)=κ • V (0,r)

theorem ClassificationInput.other_end_actual_compact_true_marked_frame_family_pays_one_radius_for_the_true_disk_covariant_rate_in_finitely_many_genuine_charts
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ y:P,Continuous (γ y)) (hb:Continuous (fun y:P => γ y 0))
    (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel) (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (σ:P→ℝ→P) (hsig:∀ y:P,Continuous (σ y) ∧ σ y 0=y)
    (hR:∀ y:P,∀ s:ℝ,γ y s=γ (σ y s) 0 ∧ ∀ i:Fin 2,E y i s=E (σ y s) i 0)
    (hH:∀ y:P,γ y 0∈H.HplusClosed ∧ γ y 0∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y:P,let q:=γ y 0
      H.g q (L q) (L q)=0 ∧ H.g q (L q) (H.timeDirection q)≠0 ∧ H.g q (L q) (E y 0 0)=0 ∧ H.g q (L q) (E y 1 0)=0)
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ y:P,∀ j:M,∀ s:ℝ,γ y s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ y) L (E y) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector lam j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hα:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E) :
    H.OwnsUniformFiniteChartRadialRate γ L E lam:=by
  let b:=fun y:P => γ y 0
  let k:=fun y:P => L (b y)
  let U:=fun y:P => E y 0 0
  let V:=fun y:P => E y 1 0
  have hΓ(y:P):γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ),γ y t∈H.HplusClosed) ∧
      ∀ j:M,b y∈(extChartAt STModel j).source →
        HasDerivAt (fun t:ℝ => (extChartAt STModel j) (γ y t)) (chartForward j (b y) (k y)) 0:=by
    refine ⟨rfl,(hγ y).continuousAt,Eventually.of_forall (fun t => (congrArg (fun q:M => q∈H.HplusClosed) (hR y t).1).mpr (hH (σ y t)).1),?_⟩
    intro j hj
    let A:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
    let B:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
    exact (B.comp A).hasFDerivAt.comp_hasDerivAt 0 (hDyn y j 0 hj).1
  obtain ⟨Dom,D,I,ε,hε,hCov⟩:=H.other_end_actual_same_finite_horizon_graph_cover_pays_both_original_radial_flights_and_ambient_Jacobi_two_jets_on_whole_native_disks
    b hb k U V hH hSlots (fun y => ⟨(hSt y).snd.fst,(hSt y).snd.snd⟩) γ hΓ L E hSt
  obtain ⟨η,hη,hClock⟩:=hα
  refine ⟨I,min ε η,lt_min hε hη,?_⟩
  intro y
  obtain ⟨x,hx,N,hN,hP⟩:=hCov y
  refine ⟨x,hx,?_⟩
  intro a ha
  let p:=b x
  let e:=extChartAt STModel p
  let o:=e p
  let T:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(D x).L
  let w:=fun t:ℝ => a.1 • E y 0 t+a.2 • E y 1 t
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ y q.1,q.2 • w q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ y q.1,q.2 • w q.1),L (γ y q.1))).2
  let J:=fun q:ℝ×ℝ => e (F q)
  let Y:=fun q:ℝ×ℝ => chartForward p (F q) (K q)
  have hε':‖a‖<ε:=ha.trans_le (min_le_left _ _)
  have hη':‖a‖<η:=ha.trans_le (min_le_right _ _)
  have hy:y∈N:=mem_of_mem_nhds hN
  have hp:γ y 0∈e.source:=(hP y hy a hε').1
  have hTend:Tendsto (σ y) (𝓝 0) (𝓝 y):=by simpa only [(hsig y).2] using ((hsig y).1.continuousAt (x:=(0:ℝ))).tendsto
  have hStrip:∀ᶠ t:ℝ in 𝓝 0,H.OwnsClosedPhysicalRadialStripAt p o T (γ y t) (w t) (L (γ y t)):=by
    filter_upwards [hTend.eventually hN] with t ht
    let s:=σ y t
    let f:=fun (q:M) (u v:SpaceTimeModel) => H.OwnsClosedPhysicalRadialStripAt p o T q (a.1 • u+a.2 • v) (L q)
    have hS:f (γ s 0) (E s 0 0) (E s 1 0):=(hP s ht a hε').2.2
    change f (γ y t) (E y 0 t) (E y 1 t)
    exact (congrArg (fun q:M => f q (E y 0 t) (E y 1 t)) (hR y t).1).mpr
      ((congrArg₂ (f (γ s 0)) ((hR y t).2 0) ((hR y t).2 1)).mpr hS)
  have hn(r:ℝ)(hr:r∈Icc (0:ℝ) 1):‖r • a‖≤‖a‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1];exact mul_le_of_le_one_left (norm_nonneg a) hr.2
  have hJet(r:ℝ)(hr:r∈Icc (0:ℝ) 1):ContDiffAt ℝ (1+1) J (0,r) ∧ ContDiffAt ℝ (1+1) Y (0,r):=
    H.other_end_actual_native_two_jet_of_the_open_radial_pair_in_a_given_chart_supplies_both_time_and_radius_jets_of_the_same_original_geodesic_disk
      p (γ y) (hγ y) L (E y) lam 0 r a hp (fun t => hDyn y p t) (hP y hy (r • a) ((hn r hr).trans_lt hε')).2.1
  have hTime(r:ℝ)(hr:r∈Icc (0:ℝ) 1):MDifferentiableAt RModel STModel (fun t:ℝ => F (t,r)) 0 ∧
      ∃ c:ℝ,mfderiv RModel STModel (fun t:ℝ => F (t,r)) 0 (1:ℝ)=c • K (0,r):=by
    let B:=H.originalMarkedOrbitDisk (γ y) (E y) (r • a)
    have hv(t:ℝ):genuineScreenDiskLaunch (E y 0 t) (E y 1 t) (r • a)=r • w t:=by
      change (r*a.1) • E y 0 t+(r*a.2) • E y 1 t=r • (a.1 • E y 0 t+a.2 • E y 1 t)
      rw [smul_add,smul_smul,smul_smul]
    have hB:(fun t:ℝ => F (t,r))=B:=funext (fun t => congrArg (fun v:SpaceTimeModel => H.actualExpBase (γ y t,v)) (hv t).symm)
    have hK:K (0,r)=H.originalMarkedOrbitRadial (γ y) L (E y) (r • a,0):=
      congrArg (fun v:SpaceTimeModel => (H.generatorActualTransportEnd ((γ y 0,v),L (γ y 0))).2) (hv 0).symm
    obtain ⟨hD,_,_,_,hC⟩:=hClock (r • a) ((hn r hr).trans_lt hη') y 0
    rw [hB,hK]
    exact ⟨hD,_,hC⟩
  have hRate:=H.other_end_actual_on_one_true_radial_strip_in_any_selected_original_chart_the_parallel_null_has_its_same_base_nonaffinity_at_every_radius
    p o T (γ y) L (E y) lam w hp (hDyn y p 0 hp).1 hStrip hJet hTime
  dsimp only
  intro r hr
  exact ⟨(hRate r hr).1,(hJet r hr).1,(hJet r hr).2,(hRate r hr).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_true_marked_frame_family_pays_one_radius_for_the_true_disk_covariant_rate_in_finitely_many_genuine_charts
