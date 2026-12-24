import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_BARE_ORDINARY_SHEET_IS_LOCALLY_PARAMETRIZED_BY_NONVANISHING_TRUE_NULL_GENERATOR_LINES_AND_TWO_GENUINE_TRANSVERSE_LABELS_WITH_THE_EXACT_ORIGINAL_HORIZON_IMAGE_R4
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_NULL_ARC_IN_ONE_ORIGINAL_ORDINARY_SPACETIME_ROOM_HAS_IDENTICAL_ANGULAR_LABELS_AT_ITS_ACTUAL_PHYSICAL_ENDPOINTS_USING_ONLY_THE_ORIGINAL_METRIC_AND_VELOCITY_R5
import TOD6_OTHER_END_ACTUAL_A_TRUE_CURVE_WRITTEN_IN_AN_ACTUAL_AFFINE_SPACETIME_BOX_HAS_ITS_INTRINSIC_NONZERO_NULL_VELOCITY_AND_EXACT_PHYSICAL_METRIC_WITHOUT_ANY_AMBIENT_LIFT_HYPOTHESIS_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_original_ordinary_horizon_owns_a_genuine_spacetime_coordinate_germ_with_exact_inverse_zero_face_and_nonzero_intrinsic_null_time_lines
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ord:p∈H.Hplus):
    ∃ (Φ:OriginalGeneratorTubeParameters→M) (ρ:M→OriginalGeneratorTubeParameters),
      Φ 0=p ∧ ρ p=0 ∧ ContinuousAt Φ 0 ∧ ContinuousAt ρ p ∧
      ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (1+1) Φ 0 ∧
      ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) ρ p ∧
      (∃ O:Set M,IsOpen O ∧ p∈O ∧ ∀(a b:ℝ),a≤b→∀(c:ℝ→M),ContinuousOn c (Icc a b)→MapsTo c (Icc a b) O→MapsTo c (Icc a b) H.HplusClosed→
        (∀t∈Ioo a b,MDifferentiableAt RModel STModel c t ∧ H.g (c t) (velocity c t) (velocity c t)=0)→(ρ (c b)).2.1=(ρ (c a)).2.1) ∧
      (∀ᶠ x:M in 𝓝 p,Φ (ρ x)=x) ∧
      ∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ρ (Φ q)=q ∧ (Φ q∈H.HplusClosed ↔ q.2.2=0) ∧
        (q.2.2=0 →
          let c:=fun t:ℝ=>Φ (t,q.2)
          MDifferentiableAt RModel STModel c q.1 ∧ velocity c q.1≠0 ∧ H.g (Φ q) (velocity c q.1) (velocity c q.1)=0):=by
  obtain ⟨V,_,_,D,regular,W,U,w0,u0,wc,uc,left,speed,box⟩:=
    H.the_original_ordinary_sheet_has_its_own_true_nonstationary_two_label_local_parametrization_by_genuine_nonzero_null_lines p ord
  let e:=extChartAt STModel p
  let z:=e p
  let A:=fun q:OriginalGeneratorTubeParameters=>z+D.L (U q)
  let B:=fun x:M=>D.L.symm (e x-z)
  let Φ:=fun q:OriginalGeneratorTubeParameters=>e.symm (A q)
  let ρ:=fun x:M=>W (B x)
  have ep:p∈e.source:=mem_extChartAt_source p
  have zt:z∈e.target:=e.map_source ep
  have A0:A 0=z:=by change z+D.L (U 0)=z;rw [u0,map_zero,add_zero]
  have B0:B p=0:=by change D.L.symm (z-z)=0;rw [sub_self,map_zero]
  have Ac:ContinuousAt A 0:=continuousAt_const.add (D.L.continuous.continuousAt.comp uc.continuousAt)
  have Bc:ContinuousAt B p:=D.L.symm.continuous.continuousAt.comp
    (((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ep)).sub continuousAt_const)
  have bt:Tendsto B (𝓝 p) (𝓝 0):=B0 ▸ Bc.tendsto
  have atg:∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters),A q∈e.target:=
    Ac.eventually ((isOpen_extChartAt_target p).mem_nhds (A0.symm ▸ zt))
  have P0:Φ 0=p:=by change e.symm (A 0)=p;rw [A0,e.left_inv ep]
  have R0:ρ p=0:=by change W (B p)=0;rw [B0,w0]
  have Pc:ContinuousAt Φ 0:=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (A0.symm ▸ zt))).comp Ac
  have Rc:ContinuousAt ρ p:=(show ContinuousAt W (B p) from B0.symm ▸ wc.continuousAt).comp Bc
  have A2:ContDiffAt ℝ (1+1) A 0:=contDiffAt_const.add (D.L.contDiff.contDiffAt.comp 0 uc)
  have invS:ContMDiffAt STModel STModel ∞ e.symm (A 0):=(contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (A0.symm ▸ zt))
  have inv2:ContMDiffAt STModel STModel (1+1) e.symm (A 0):=invS.of_le (by simp)
  have P2:ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel (1+1) Φ 0:=inv2.comp 0 (contMDiffAt_iff_contDiffAt.mpr A2)
  have eS:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using ep)
  have e2:ContMDiffAt STModel STModel (1+1) e p:=eS.of_le (by simp)
  have sh:ContDiffAt ℝ (1+1) (fun y:SpaceTimeModel=>D.L.symm (y-z)) z:=D.L.symm.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
  have B2:ContMDiffAt STModel STModel (1+1) B p:=(show ContMDiffAt STModel STModel (1+1) (fun y:SpaceTimeModel=>D.L.symm (y-z)) z from contMDiffAt_iff_contDiffAt.mpr sh).comp p e2
  have wz:ContDiffAt ℝ (1+1) W (B p):=B0.symm ▸ wc
  have R2:ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) ρ p:=(show ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) (1+1) W (B p) from contMDiffAt_iff_contDiffAt.mpr wz).comp p B2
  have same:=D.two_physical_events_joined_by_any_original_null_arc_in_one_actual_ordinary_room_have_the_same_genuine_generator_label regular W wc speed
  refine ⟨Φ,ρ,P0,R0,Pc,Rc,P2,R2,same,?_,?_⟩
  · filter_upwards [(isOpen_extChartAt_source p).mem_nhds ep,bt.eventually left] with x xs xu
    change e.symm (z+D.L (U (W (B x))))=x
    rw [xu];change e.symm (z+D.L (D.L.symm (e x-z)))=x
    rw [D.L.apply_symm_apply,show z+(e x-z)=e x by abel,e.left_inv xs]
  · filter_upwards [box,atg] with q hq ht
    have bj:B (Φ q)=U q:=by
      change D.L.symm (e (e.symm (A q))-z)=U q
      rw [e.right_inv ht];change D.L.symm ((z+D.L (U q))-z)=U q
      rw [add_sub_cancel_left,D.L.symm_apply_apply]
    refine ⟨(congrArg W bj).trans hq.1,hq.2.1,?_⟩
    intro zero
    obtain ⟨ne,nul,d⟩:=hq.2.2 zero
    obtain ⟨md,_,ker,sq⟩:=D.the_native_affine_chart_reconstruction_of_an_actual_curve_has_its_true_physical_velocity_and_original_metric_at_every_admissible_point (fun t:ℝ=>U (t,q.2)) q.1 _ d ht
    exact ⟨md,fun v=>ne (ker.mp v),sq.trans nul⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_ordinary_horizon_owns_a_genuine_spacetime_coordinate_germ_with_exact_inverse_zero_face_and_nonzero_intrinsic_null_time_lines
