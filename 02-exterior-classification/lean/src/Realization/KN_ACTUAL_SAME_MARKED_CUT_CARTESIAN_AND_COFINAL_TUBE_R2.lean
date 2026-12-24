
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_EXACT_CARTESIAN_GRAPH_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPATIAL_JETS_RESTRICT_AFFINE_R3
import TOD2_REALIZATION_KN_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R3

/-! The very same native graph reads constant Cartesian time on
the full marked tail. Its stationary saturation contains every
event at all times on the corresponding original radial tail. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace ConverseGlue MPCenters
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1870000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_cut_far_real_cartesian_marking (P:Parameters)
    (ρ τ:ℝ) (hρ:0<ρ) (x:knActualShiftedCartesianOpen P)
    (X:outer P+2*ρ≤‖x.val‖+P.M) :
    (knActualCartesianWrite P (knActualOriginalCutGraph P ρ τ hρ x)).val=
      originalActualAffineCartesianTimeSlice τ x.val := by
  let A:=knActualShiftedCartesianRadialSphereHomeomorph P
  let p:=A.symm x
  have r:p.1.val=‖x.val‖+P.M:=rfl
  have W:= (kn_actual_original_cut_radial_all_time_reads P ρ hρ).2.1 p.1.val (r.symm ▸ X)
  change actualMPAssembleCartesian
      (τ-knActualOriginalCutRadial P ρ hρ p.1.val,WithLp.ofLp (A p).val)=_
  rw [A.apply_symm_apply,W,sub_zero]
  change τ • eAxis 0+(∑i:Ix3,x.val i • eAxis i.succ)=_
  rfl

theorem kn_actual_original_cut_marking_gives_cofinal_stationary_saturation
    (P:Parameters) (lo hi ρ τ R:ℝ) (hl:lo<outer P) (hh:outer P<hi) (hρ:0<ρ) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let f:=exteriorIncl e
    let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
    let S:=knActualShiftedCartesianOpen P
    let j:=f∘knActualOriginalCutGraph P ρ τ hρ
    let A:=j '' {x:S|R<‖x.val‖}
    A⊆range f∧f '' {y:KNExteriorCarrier P|R+P.M<y.2.1.val}⊆saturation φ A := by
  intro e f φ S j A
  constructor
  · rintro z ⟨x,_,rfl⟩
    exact ⟨knActualOriginalCutGraph P ρ τ hρ x,rfl⟩
  · rintro z ⟨y,Y,rfl⟩
    let F:=knActualShiftedCartesianRadialSphereHomeomorph P
    let x:=F y.2
    let q:=knActualOriginalCutGraph P ρ τ hρ x
    let t:=y.1-q.1
    have qY:q.2=y.2:=F.symm_apply_apply y.2
    have N : ‖x.val‖+P.M=y.2.1.val:=by
      change (F.symm x).1.val=y.2.1.val
      rw [F.symm_apply_apply]
    have st:x∈{x:S|R<‖x.val‖}:=by
      change R+P.M<y.2.1.val at Y
      change R<‖x.val‖
      linarith only [Y,N]
    have m : j x∈A:=mem_image_of_mem j st
    have J : knOriginalExteriorTimeShift P t q=y:=by
      apply Prod.ext
      · change q.1+t=y.1
        unfold t
        ring
      · exact qY
    refine ⟨t,j x,m,?_⟩
    change knOriginalOnlyIngoingStationaryShift P lo hi hl hh t (f q)=f y
    exact (kn_actual_ingoing_glued_stationary_reads_exterior P lo hi hl hh t q).trans (congrArg f J)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_cut_far_real_cartesian_marking
#print axioms EMClassification.KNConverse.kn_actual_original_cut_marking_gives_cofinal_stationary_saturation
