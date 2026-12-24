import TOD4_TOD5_S1_ACTUAL_SAME_NORMALIZED_LOCAL_RADIAL_OBSERVATION_HAS_HALF_UNIT_GROWTH_ON_TRUE_SOURCE_R5
import TOD4_TOD5_S1_ACTUAL_TRUE_MOVING_PARALLEL_DIRECTION_HAS_ONE_SHORT_CLOCK_FOR_THE_ENTIRE_RADIAL_SUPPORT_R3
import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2

open Set Filter Function MeasureTheory Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.StationaryRicci
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- Test one originally causal direction by its affine native germ.
Only its initial velocity needs to be causal. The displaced curves
remain strictly wider on a uniform actual short time by their open
bound at zero. This avoids requiring that the straight chart segment
itself be an original null geodesic. -/
theorem ClassificationInput.actualS1_same_normalized_native_radial_read_has_half_margin_at_every_supported_launch
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (ε : ℝ)
    (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p)
    (π : X→M) (W : Set X) (B : OpenPartialHomeomorph X M) (BW : B.source⊆W)
    (read : EqOn π B B.source) (BO : B.target⊆O)
    (h : W→ℝ)
    (growth : ∀ a b : W,∀ l,ActualS1LiftedNativeWiderPath H V ε π W a.val b.val l→h a+l≤h b)
    (a : M→ℝ) (aS : LowerSemicontinuous a) (D : ℝ) (D0 : 0≤D) (aB : ∀ y,0≤a y ∧ a y≤D)
    (aR : ∀ y : B.target,a y.val=h ⟨B.symm y.val,BW (B.map_target y.property)⟩)
    (ψ : ℝ→ℝ) (ψ0 : ∀ t,0≤ψ t) (z w : SpaceTimeModel) (zU : z∈R.U) (σ : ℝ)
    (F : SpaceTimeModel→ℝ) (F' : DifferentiableAt ℝ F z)
    (Fread : ∀ y∈R.U,F y=R.average ψ a y/R.mass ψ y) :
    let g := H.actualS1AuxiliaryWrittenMetric V p
    let ρ := fun u=>actualS1MetricRadialDensity g ψ (z,u)
    let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p B.target
    Integrable ρ volume→0<∫ u,ρ u →
    (∀ u,σ<‖u‖→ρ u=0) →
    (∀ u : SpaceTimeModel,‖u‖≤σ→
      (z,u)∈R.A.domain ∧
      let s := actualS1TemporalExpDisplacedPhase g R.A.exp ((z,w),u)
      s∈Q ∧ (1/4:ℝ)<H.originalAuxiliaryNullMetric V p s.1 s.2 s.2) →
    (1/2:ℝ)≤fderiv ℝ F z w := by
  intro g ρ Q Iρ m0 ρs init
  let e := extChartAt STModel p
  let A := actualS1AuxiliaryNativeTube p O
  let E := R.A.exp
  let Q' : Set GeodesicState := Q∩{y | (1/4:ℝ)<chartB g y.1 y.2 y.2}
  have zA : z∈A := R.Ktube (R.UK zU)
  obtain ⟨Ao,GS,reg,pos,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  have sym (y : SpaceTimeModel) (i j : Ix4) : g y i j=g y j i := by
    rw [←chartB_axes g y i j,←chartB_axes g y j i]
    exact H.actualS1_auxiliary_written_metric_is_symmetric V p y (eAxis i) (eAxis j)
  have Γ : ContinuousOn (chartGamma g) A :=
    (actual_chartGammaCLM_smooth _ _ Ao GS (fun y Y=>(reg y Y).2.1)).continuousOn
  have gC : ContinuousOn (chartB g) A := (actual_chartMetricCLM_smooth _ _ GS).continuousOn
  obtain ⟨Qo,_⟩ := H.actualS1_true_native_wider_phase_is_open_with_same_length_density V VS ε p B.target
    B.open_target (fun y Y=>KT y (BO Y))
  let T : Set GeodesicState := Prod.fst ⁻¹' A
  have To : IsOpen T := Ao.preimage continuous_fst
  have QC : ContinuousOn (fun s : GeodesicState=>chartB g s.1 s.2 s.2) T :=
    ((gC.comp continuous_fst.continuousOn (fun _ Z=>Z)).clm_apply continuous_snd.continuousOn).clm_apply
      continuous_snd.continuousOn
  have QT : Q⊆T := fun _ Y=>⟨Y.1,BO Y.2.1⟩
  have Q'o : IsOpen Q' := by
    have E : Q'=Q∩(T∩(fun s : GeodesicState=>chartB g s.1 s.2 s.2) ⁻¹' Ioi (1/4:ℝ)) := by
      ext s
      exact ⟨fun S=>⟨S.1,QT S.1,S.2⟩,fun S=>⟨S.1,S.2.2⟩⟩
    rw [E]
    exact Qo.inter (QC.isOpen_inter_preimage To isOpen_Ioi)
  let x (t : ℝ) := z+t•w
  let v : ℝ→SpaceTimeModel := fun _=>w
  have x0 : x 0=z := by simp [x]
  have xd (t : ℝ) : HasDerivAt x w t :=
    by simpa only [one_smul,id_eq] using ((hasDerivAt_id' t).smul_const w).const_add z
  have xc : Continuous x := continuous_iff_continuousAt.mpr (fun t=>(xd t).continuousAt)
  have xU : x 0∈R.U := by simpa only [x0] using zU
  have window : ∀ᶠ t in 𝓝 (0:ℝ),x t∈R.U :=
    (xc.continuousAt (x:=(0:ℝ))).tendsto.eventually (R.Uo.eventually_mem xU)
  obtain ⟨r,r0,T⟩ := Metric.nhds_basis_closedBall.mem_iff.mp window
  have Xu (t : ℝ) (T' : t∈Icc (0:ℝ) r) : x t∈R.U := by
    apply T
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg T'.1]
    exact T'.2
  obtain ⟨P,P0,PD,pair⟩ := actualS1_auxiliary_parallel_operator_on_short_physical_clock
    g A reg sym Γ r r0 x v (fun t T=>R.Ktube (R.UK (Xu t T)))
    (fun t _=>xd t) continuousOn_const
  have pc : ContinuousOn P (Icc (0:ℝ) r) := fun t T=>(PD t T).continuousAt.continuousWithinAt
  have ES : ContDiffOn ℝ 1 E R.A.domain :=
    fun y Y=>((R.A.joint_regular Y).snd.of_le (by simp)).contDiffWithinAt
  let U : Set (GeodesicState×SpaceTimeModel) := {s | s.1.1∈A ∧
    (s.1.1,s.2)∈R.A.domain ∧ actualS1TemporalExpDisplacedPhase g E s∈Q'}
  have Uo : IsOpen U := actualS1_actual_displaced_phase_in_any_open_receiving_room_is_jointly_open
    R.A Ao Γ ES Q' Q'o
  have initial (u : SpaceTimeModel) (U' : u∈closedBall (0:SpaceTimeModel) σ) :
      ((x 0,w),P 0 u)∈U := by
    have R' : ‖u‖≤σ := by simpa only [mem_closedBall,dist_zero_right] using U'
    change x 0∈A ∧ (x 0,P 0 u)∈R.A.domain ∧ actualS1TemporalExpDisplacedPhase g E ((x 0,w),P 0 u)∈Q'
    rw [x0,P0,ContinuousLinearMap.id_apply]
    refine ⟨zA,(init u R').1,(init u R').2.1,?_⟩
    let D := actualS1TemporalExpDisplacedPhase g E ((z,w),u)
    change (1/4:ℝ)<chartB (H.actualS1AuxiliaryWrittenMetric V p) D.1 D.2 D.2
    rw [H.actualS1_auxiliary_written_metric_reads_same_original_form]
    exact (init u R').2.2
  obtain ⟨b,b0,br,B'⟩ := actualS1_observation_time_common_for_all_actual_radial_launches x P w r r0
    xc.continuousOn pc (closedBall (0:SpaceTimeModel) σ) (isCompact_closedBall _ _) U Uo initial
  have cut : Icc (0:ℝ) b⊆Icc (0:ℝ) r := fun _ Y=>⟨Y.1,Y.2.trans br⟩
  have U' (t : ℝ) (T : t∈Icc (0:ℝ) b) (u : SpaceTimeModel)
      (u0 : 0<actualS1MetricRadialDensity g ψ (x 0,u)) : ((x t,w),P t u)∈U := by
    apply B' t T u
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun N=>u0.ne' (by simpa only [x0] using ρs u N))
  have d : HasDerivAt (F∘x) (fderiv ℝ F z w) 0 := by
    have J : DifferentiableAt ℝ F (x 0) := by simpa only [x0] using F'
    simpa only [x0] using (J.hasFDerivAt.comp_hasDerivAt 0 (xd 0))
  apply H.actualS1_same_normalized_radial_averaging_gains_half_of_the_actual_clock
    V ε O p R π W B BW read (fun y Y=>KT y (BO Y)) VS h growth a aS D D0 aB aR
    ψ ψ0 b b0 x v P (by simpa only [x0] using Iρ) (by simpa only [x0] using m0)
    (by simpa only [x0] using pos z zA) Γ (fun t T=>R.Ktube (R.UK (Xu t (cut T))))
    (fun t _=>xd t) continuousOn_const (fun t T=>PD t (cut T)) (fun t T=>pair t (cut T))
    (fun t T u U0=>(U' t T u U0).2.1) (fun t T u U0=>by
      have J := (U' t T u U0).2.2
      refine ⟨J.1,?_⟩
      rw [←H.actualS1_auxiliary_written_metric_reads_same_original_form]
      exact J.2)
    (F∘x) _ d
  exact fun t T=>Fread (x t) (Xu t (cut T))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_normalized_native_radial_read_has_half_margin_at_every_supported_launch
