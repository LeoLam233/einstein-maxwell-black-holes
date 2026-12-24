import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_AUXILIARY_UNIT_STATES
import TOD4_S1_ACTUAL_TEMPORAL_EXP_DISPLACED_ORIGINAL_PHASE
import TOD4_S1_ACTUAL_SAME_PHYSICAL_BOUNDED_LSC_VALUE_LOCAL_NORMALIZED_SMOOTHER_R3
import TOD4_S1_ACTUAL_AUXILIARY_GEODESIC_PHASE_RECHART_AND_SPRAY_R3
import TOD4_S1_ACTUAL_OPEN_NATIVE_PHASE_FOR_TEMPORAL_PATH_PERTURBATION_R3

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.StationaryRicci
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- On a compact native branch buffer, the true auxiliary exponential
displaces every originally future causal unit tangent into the same
strict wider physical branch with speed larger than 1/2. Both the
chart-valid neighborhood and the velocity bound have one radius for
the entire compact base/direction family, including null directions. -/
theorem ClassificationInput.actualS1_every_causal_unit_launch_in_a_true_closed_branch_buffer_has_one_displaced_wider_radius
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O Y : Set M) (Oo : IsOpen O) (Yo : IsOpen Y) (YO : Y⊆O)
    (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p)
    (L : Set SpaceTimeModel) (Lc : IsCompact L) (LK : L⊆R.K)
    (LY : MapsTo (extChartAt STModel p).symm L Y) (ε : ℝ) (ε0 : 0<ε) :
    let g := H.actualS1AuxiliaryWrittenMetric V p
    let g₁ := coordTensor H.g p
    let W := writtenTime V p
    let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p Y
    ∃ δ>0,∀ z∈L,∀ u : SpaceTimeModel,chartB g z u u=1→
      chartB g₁ z u u≤0→chartB g₁ z u (W z)≤0→
      ∀ v : SpaceTimeModel,‖v‖≤δ→
        (z,v)∈R.A.domain ∧
        let q := actualS1TemporalExpDisplacedPhase g R.A.exp ((z,u),v)
        q∈Q∧(1/4:ℝ)<H.originalAuxiliaryNullMetric V p q.1 q.2 q.2 := by
  intro g g₁ W Q
  let e := extChartAt STModel p
  let A := actualS1AuxiliaryNativeTube p O
  let B : Set SpaceTimeModel := e.target∩e.symm ⁻¹' Y
  have AB : B⊆A := fun _ Z=>⟨Z.1,YO Z.2⟩
  have Bo : IsOpen B :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) Yo
  have LA : L⊆A := LK.trans R.Ktube
  have LB : L⊆B := fun z Z=>⟨(LA Z).1,LY Z⟩
  obtain ⟨Ao,GS,reg,GP,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  have gc : ContinuousOn (chartB g) A := (actual_chartMetricCLM_smooth _ _ GS).continuousOn
  have Γ : ContinuousOn (chartGamma g) A :=
    (actual_chartGammaCLM_smooth _ _ Ao GS (fun z Z=>(reg z Z).2.1)).continuousOn
  have WC : ContinuousOn W A := fun z Z=>(VS p z Z.1).continuousAt.continuousWithinAt
  have g₁C : ContinuousOn (chartB g₁) A := (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono inter_subset_left
  have tim (z : SpaceTimeModel) (Z : z∈A) : chartB g₁ z (W z) (W z)<0 := by
    have Z' := e.map_target Z.1
    have h := H.chartPair p Z' (V (e.symm z)) (V (e.symm z))
    change chartB g₁ (e (e.symm z)) (W z) (W z)=H.g (e.symm z) (V (e.symm z)) (V (e.symm z)) at h
    rw [e.right_inv Z.1] at h
    exact h.trans_lt (KT (e.symm z) Z.2)
  let cone := actual_chart_cone_with_local_observer H.g H.g_smooth H.lorentz V p
    (show A⊆e.target from inter_subset_left) WC (fun _ Z=>KT _ Z.2)
  let P : Set GeodesicState := {z | z.1∈L∧chartB g z.1 z.2 z.2=1}
  have Pc : IsCompact P := actualS1_auxiliary_unit_tangents_over_native_compact_are_compact g A L Lc LA gc GP
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp Pc
  let k (z : GeodesicState) := chartB g₁ z.1 z.2 z.2
  let m (z : GeodesicState) := chartB g₁ z.1 z.2 (W z.1)
  have bC : ContinuousOn (fun z : GeodesicState=>chartB g₁ z.1 z.2) P :=
    (g₁C.comp continuous_fst.continuousOn (fun _ Z=>LA Z.1)).clm_apply continuous_snd.continuousOn
  have kc : Continuous (fun z : P=>k z.val) := continuousOn_iff_continuous_domRestrict.mp
    (bC.clm_apply continuous_snd.continuousOn)
  have mc : Continuous (fun z : P=>m z.val) := continuousOn_iff_continuous_domRestrict.mp
    (bC.clm_apply (WC.comp continuous_fst.continuousOn (fun _ Z=>LA Z.1)))
  let C : Set P := (fun z : P=>(k z.val,m z.val)) ⁻¹' (Iic (0:ℝ)×ˢIic (0:ℝ))
  have Cc : IsCompact C :=
    isCompact_univ.of_isClosed_subset ((isClosed_Iic.prod isClosed_Iic).preimage (kc.prodMk mc)) (subset_univ _)
  let K : Set GeodesicState := Subtype.val '' C
  have Kc : IsCompact K := Cc.image continuous_subtype_val
  let Q' : Set GeodesicState := Q∩{z | (1/4:ℝ)<chartB g z.1 z.2 z.2}
  obtain ⟨Qo,_⟩ := H.actualS1_true_native_wider_phase_is_open_with_same_length_density V VS ε p Y Yo
    (fun y Y=>KT y (YO Y))
  let D : Set GeodesicState := Prod.fst ⁻¹' B
  have Do : IsOpen D := Bo.preimage continuous_fst
  have Cg : ContinuousOn (fun z : GeodesicState=>chartB g z.1 z.2 z.2) D :=
    ((gc.comp continuous_fst.continuousOn (fun _ Z=>AB Z)).clm_apply continuous_snd.continuousOn).clm_apply
      continuous_snd.continuousOn
  have Q'D : Q'⊆D := fun _ Z=>⟨Z.1.1,Z.1.2.1⟩
  have Q'o : IsOpen Q' := by
    have E : Q'=Q∩(D∩(fun z : GeodesicState=>chartB g z.1 z.2 z.2) ⁻¹' Ioi (1/4:ℝ)) := by
      ext z
      constructor
      · intro Z
        exact ⟨Z.1,Q'D Z,Z.2⟩
      · intro Z
        exact ⟨Z.1,Z.2.2⟩
    rw [E]
    exact Qo.inter (Cg.isOpen_inter_preimage Do isOpen_Ioi)
  have QK : K⊆Q' := by
    rintro z ⟨u,C',rfl⟩
    have base : u.val.1∈L := u.property.1
    have bb : u.val.1∈B := LB base
    have unit : chartB g u.val.1 u.val.2 u.val.2=1 := u.property.2
    have nonzero : u.val.2≠0 := by
      intro E
      rw [E,map_zero] at unit
      exact zero_ne_one unit
    let q := chartB g₁ u.val.1
    let w := W u.val.1
    let a := u.val.2
    have unit' : horizon_auxiliary_observer_form q w a a=1 := by
      change H.originalAuxiliaryNullMetric V p u.val.1 a a=1
      rw [←H.actualS1_auxiliary_written_metric_reads_same_original_form]
      exact unit
    have s : ∀ v w,q v w=q w v := fun v w=>chartB_symm H.g H.lorentz p _ v w
    have aC : q a a≤0 := C'.1
    have t : q w w<0 := tim u.val.1 (LA base)
    have aF : q a w<0 := lt_of_le_of_ne C'.2 (cone.pair_ne_zero (LA base) nonzero aC t)
    have E := actualS1_widened_same_auxiliary_unit_cone_has_strict_margin q w a ε ε0 aC unit'
    have N := actualS1_widened_observer_preserves_same_future_sign q s w a t ε ε0.le
    exact ⟨⟨bb.1,bb.2,by
      change 0<horizon_auxiliary_observer_form q w a a
      rw [unit']; norm_num,
      E.2,N.2.mpr aF⟩,by
        change (1/4:ℝ)<chartB g u.val.1 a a
        rw [unit]; norm_num⟩
  have zero (z : GeodesicState) (Z : z∈K) : z.1∈A ∧ (z.1,0)∈R.A.domain := by
    obtain ⟨u,_,rfl⟩ := Z
    exact ⟨LA u.property.1,R.domain _ (LK u.property.1) 0 (by simpa only [norm_zero] using R.δpos.le)⟩
  obtain ⟨δ,δ0,Dδ⟩ := actualS1_exp_displacement_has_uniform_wider_phase R.A
    (H.actualS1_positive_auxiliary_written_spray_is_regular V O Oo KT VS p) Ao Γ
    (fun z Z=>((R.A.joint_regular Z).snd.of_le (by simp)).contDiffWithinAt)
    K Kc Q' Q'o QK zero
  refine ⟨δ,δ0,fun z Z u U N F v V'=>?_⟩
  let x : P := ⟨(z,u),Z,U⟩
  have X : (z,u)∈K := ⟨x,⟨N,F⟩,rfl⟩
  obtain ⟨D',S⟩ := Dδ (z,u) X v V'
  refine ⟨D',S.1,?_⟩
  rw [←H.actualS1_auxiliary_written_metric_reads_same_original_form]
  exact S.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_causal_unit_launch_in_a_true_closed_branch_buffer_has_one_displaced_wider_radius
