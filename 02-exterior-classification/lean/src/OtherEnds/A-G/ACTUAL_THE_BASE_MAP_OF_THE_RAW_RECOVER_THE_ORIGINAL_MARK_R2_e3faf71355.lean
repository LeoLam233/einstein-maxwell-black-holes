import TOD6_OTHER_END_ACTUAL_ON_THE_ONE_ORIGINAL_COMPACT_FRAME_CARRIER_EVERY_PHYSICAL_TIME_HAS_ITS_OWN_EXACT_RETURNED_MARKED_STATE_THE_SAME_CLOCK_PRICE_AND_THE_SAME_TRUE_ODE
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- No arbitrary identification of returning phase labels: their physical
base determines the actual auxiliary-unit null tangent, since the original
normalization rescales it positively to the same original field L. -/
theorem ClassificationInput.other_end_actual_compact_ordinary_unit_phase_base_is_a_closed_embedding_from_its_own_positive_normalization
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (D:Set M)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (L:(q:M)→TVec q) (a:A→ℝ) (h:∀ x:A,0<a x ∧ L x.val.raw.1=a x • x.val.raw.2):
    Topology.IsClosedEmbedding (fun x:A => x.val.raw.1) := by
  let _ : CompactSpace A:=isCompact_iff_compactSpace.mp hA
  let b:=fun x:A => x.val.raw.1
  let k:=fun x:A => x.val.raw.2
  let G:=fun q:M => horizon_auxiliary_observer_form (H.g q) (O q)
  have hb:Continuous b:=original_horizon_phase_base_continuous.comp continuous_subtype_val
  have hNorm(x:A):G (b x) (L (b x)) (L (b x))=(a x)^2:=by
    have hu:G (b x) (k x) (k x)=1:=(hU x.property).2.1
    rw [(h x).2]
    change G (b x) (a x • k x) (a x • k x)=a x^2
    simp only [map_smul,smul_apply,smul_eq_mul,hu,mul_one,pow_two]
  apply hb.isClosedEmbedding
  intro x y hxy
  have hBase:b x=b y:=hxy
  have hs:(a x)^2=(a y)^2:=(hNorm x).symm.trans ((congrArg (fun q:M => G q (L q) (L q)) hBase).trans (hNorm y))
  have hprod:(a x-a y)*(a x+a y)=0:=by nlinarith only [hs]
  have ha:a x=a y:=sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (add_pos (h x).1 (h y).1).ne')
  have hscaled:a x • k x=a y • k y:=((h x).2.symm.trans (congrArg (fun q:M => (show SpaceTimeModel from L q)) hBase)).trans (h y).2
  have hvec:k x=k y:=by
    apply smul_right_injective SpaceTimeModel (h x).1.ne'
    exact hscaled.trans ((congrArg (fun t:ℝ => t • k y) ha).symm)
  exact Subtype.ext (congrArg OriginalHorizonPhase.mk (Prod.ext hBase hvec))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_ordinary_unit_phase_base_is_a_closed_embedding_from_its_own_positive_normalization
