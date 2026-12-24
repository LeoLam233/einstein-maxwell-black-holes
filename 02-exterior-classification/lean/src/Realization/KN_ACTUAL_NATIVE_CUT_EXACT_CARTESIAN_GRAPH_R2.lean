import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_RADIUS_HOMEOMORPH_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_CLOCK_AND_WHOLE_AFFINE_TRACE_R3

/-! The actual KN cut is one exact graph on its original shifted
Cartesian exterior, including both axes. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace Topology ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1180000
local notation "E" => SpaceTimeModel

def knActualOriginalCutGraph (P:Parameters) (ρ τ:ℝ) (hρ:0<ρ)
    (x:knActualShiftedCartesianOpen P) : KNExteriorCarrier P :=
  let p:=(knActualShiftedCartesianRadialSphereHomeomorph P).symm x
  (τ-knActualOriginalCutRadial P ρ hρ p.1.val,p)

theorem kn_actual_native_cut_is_one_exact_shifted_cartesian_graph
    (P:Parameters) (ρ τ:ℝ) (hρ:0<ρ) :
    let j:=knActualOriginalCutGraph P ρ τ hρ
    IsEmbedding j∧range j={x:KNExteriorCarrier P|knActualOriginalExteriorCutClock P ρ hρ x=τ} := by
  intro j
  let A:=knActualShiftedCartesianRadialSphereHomeomorph P
  let W:=knActualOriginalCutRadial P ρ hρ
  let U:(KNExteriorCarrier P)→knActualShiftedCartesianOpen P:=fun y=>A y.2
  have R : LeftInverse U j:=fun x=>A.apply_symm_apply x
  have WD := (kn_actual_original_cut_radial_all_time_reads P ρ hρ).1
  have Wc : Continuous (fun y:Ioi (outer P)=>W y.val):=by
    apply continuous_iff_continuousAt.mpr
    intro y
    have C : ContinuousAt W y.val:=WD.continuousOn.continuousAt (isOpen_Ioi.mem_nhds y.property)
    have D : ContinuousAt (Subtype.val:Ioi (outer P)→ℝ) y:=continuous_subtype_val.continuousAt
    exact C.comp D
  have jc : Continuous j:=by
    exact (continuous_const.sub (Wc.comp (continuous_fst.comp A.symm.continuous))).prodMk A.symm.continuous
  refine ⟨R.isEmbedding (A.continuous.comp continuous_snd) jc,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change τ-W ((A.symm x).1.val)+W ((A.symm x).1.val)=τ
    ring
  · intro hy
    change y.1+W y.2.1.val=τ at hy
    refine ⟨A y.2,?_⟩
    change (τ-W (A.symm (A y.2)).1.val,A.symm (A y.2))=y
    rw [A.symm_apply_apply]
    apply Prod.ext
    · change τ-W y.2.1.val=y.1
      linarith only [hy]
    · rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_cut_is_one_exact_shifted_cartesian_graph
