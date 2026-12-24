import TOD2_CORNER_GNC_ACTUAL_OVERLAP_TRANSPORTS_SAME_FIELDS_R2

/-! The physical Faraday two-form also agrees on the actual closed
comparison side. This uses only its bilinear continuity; an
alternating field is not forced into a metric-connection type. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
local notation "E" => SpaceTimeModel

theorem gnc_actual_continuous_written_tensor_along_two_ambient_columns
    (B:Cov2) (z:E) (f U V:E→E)
    (D:ContinuousAt f z) (C:∀i j,ContinuousAt (fun y=>B y i j) (f z))
    (HU:ContinuousAt U z) (HV:ContinuousAt V z) :
    ContinuousAt (fun y=>chartB B (f y) (U y) (V y)) z := by
  classical
  have sum (s:Finset Ix4) (k:Ix4→E→ℝ)
      (h:∀i∈s,ContinuousAt (k i) z) :
      ContinuousAt (fun y=>∑ i∈s,k i y) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _:E=>(0:ℝ)) z)
    | insert i s ni ih =>
      rw [show (fun y=>∑ j∈insert i s,k j y)=(fun y=>k i y+∑j∈s,k j y) from
        funext (fun y=>Finset.sum_insert ni)]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
  let k:=fun (i j:Ix4) (y:E)=>B (f y) i j*((U y) i*(V y) j)
  have H (i j:Ix4) : ContinuousAt (k i j) z :=
    ((C i j).comp D).mul (((axisRead i).continuous.continuousAt.comp HU).mul
      ((axisRead j).continuous.continuousAt.comp HV))
  have S (i:Ix4):ContinuousAt (fun y=>∑j:Ix4,k i j y) z :=
    sum Finset.univ (k i) (fun j _=>H i j)
  rw [show (fun y=>chartB B (f y) (U y) (V y))=(fun y=>∑i:Ix4,∑j:Ix4,k i j y) from
    funext (fun y=>chartB_eval B (f y) (U y) (V y))]
  exact sum Finset.univ _ (fun i _=>S i)

theorem gnc_actual_closed_overlap_preserves_same_physical_two_field_without_connection
    {G H:Cov2} {φ:E→E} {Q:Set E} {x:E}
    (X:x∈closure Q) (C:ContDiffAt ℝ 2 φ x)
    (Gx:∀i j,ContinuousAt (fun z=>G z i j) (φ x))
    (Hx:∀i j,ContinuousAt (fun z=>H z i j) x)
    (Eq:∀z∈Q,∀u v,immersionMetric G φ z u v=chartB H z u v)
    (u v:E) :
    immersionMetric G φ x u v=chartB H x u v := by
  have D : ContinuousAt (fderiv ℝ φ) x :=
    (C.fderiv_right (m:=1) (by norm_num)).continuousAt
  have Gu : ContinuousAt (fun z=>fderiv ℝ φ z u) x := D.clm_apply continuousAt_const
  have Gv : ContinuousAt (fun z=>fderiv ℝ φ z v) x := D.clm_apply continuousAt_const
  have L : ContinuousAt (fun z=>immersionMetric G φ z u v) x :=
    gnc_actual_continuous_written_tensor_along_two_ambient_columns G x φ _ _ C.continuousAt Gx Gu Gv
  have R : ContinuousAt (fun z=>chartB H z u v) x :=
    gnc_actual_continuous_written_tensor_along_two_ambient_columns H x id _ _ continuousAt_id Hx
      continuousAt_const continuousAt_const
  have same : (fun z=>immersionMetric G φ z u v)=ᶠ[𝓝[Q] x]fun z=>chartB H z u v :=
    (show ∀ᶠ z in 𝓝[Q] x,z∈Q from self_mem_nhdsWithin).mono (fun z zQ=>Eq z zQ u v)
  let _ : NeBot (𝓝[Q] x):=mem_closure_iff_nhdsWithin_neBot.mp X
  exact tendsto_nhds_unique L.continuousWithinAt (R.continuousWithinAt.congr' same.symm)

theorem gnc_actual_two_genuine_written_fields_read_exactly_on_closed_common_side
    {G H F:Cov2} {old new φ:E→E} {Q:Set E} {x:E}
    (X:x∈closure Q) (op:IsOpen Q)
    (C:ContDiffAt ℝ 2 φ x)
    (Gx:∀i j,ContinuousAt (fun z=>G z i j) (φ x))
    (Hx:∀i j,ContinuousAt (fun z=>H z i j) x)
    (D:∀y∈Q,DifferentiableAt ℝ φ y) (DO:∀y∈Q,DifferentiableAt ℝ old (φ y))
    (Eq:EqOn (old∘φ) new Q)
    (OG:∀y∈Q,∀u v,immersionMetric F old (φ y) u v=chartB G (φ y) u v)
    (NG:∀y∈Q,∀u v,immersionMetric F new y u v=chartB H y u v) :
    ∀u v,immersionMetric G φ x u v=chartB H x u v := by
  apply gnc_actual_closed_overlap_preserves_same_physical_two_field_without_connection X C Gx Hx
  intro y yQ
  exact gnc_actual_same_original_written_point_map_transports_metric_and_Faraday G H F old new φ y
    (D y yQ) (DO y yQ) ((op.eventually_mem yQ).mono Eq) (OG y yQ) (NG y yQ)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_continuous_written_tensor_along_two_ambient_columns
#print axioms EMClassification.WedgeEdge.gnc_actual_closed_overlap_preserves_same_physical_two_field_without_connection
#print axioms EMClassification.WedgeEdge.gnc_actual_two_genuine_written_fields_read_exactly_on_closed_common_side
