import TOD2_FORWARD_MP_ACTUAL_KILLING_NORM_ALONE_RECOGNIZES_ORIGINAL_OUTER_MODEL_END_M15
import TOD2_FORWARD_ACTUAL_OPEN_CHART_BOTH_DERIVATIVES_ARE_MUTUAL_INVERSES_M1
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_REST_MASS_FROM_SAME_MARKED_FIELDS_R9

/-! Any actual MP matching chart already gives the original stationary
rest ADM monopole, with no orientation, harmonic-address or raw cut
coordinate identity assumed. Its inverse is restricted to a genuine
outer chart. The original end eventually enters it by the physical
unit-Killing-norm gap, and all ten metric components retain the
quadratic remainder of the very same sum of native pole masses. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology GeodesicPath ConverseGlue Tod3.Recovery
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_matching_exterior_real_inverse_rest_chart_reads_same_T_and_metric
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) (z:E) (Z:z∈MPregion P):
    let J:=mfderiv STModel STModel C.invFun z
    J (eAxis 0)=α • H.T (C.invFun z) ∧ ∀u v:E,H.g (C.invFun z) (J u) (J v)=chartB P.actualMPFullNativeMetric z u v := by
  intro J
  let x:=C.invFun z
  let K:=mfderiv STModel STModel C.toFun x
  have X:x∈H.outside:=C.mapsInv Z
  have eq:C.toFun x=z:=C.right_inv Z
  have op:IsOpen (MPregion P):=by rw [mp_actual_published_region_is_same_native_Cartesian_exterior P];exact P.actualMPExteriorOpen.isOpen
  have inv:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside (MPregion P) H.actualOutside_isOpen op C x X
  change LeftInverse (mfderiv STModel STModel C.invFun (C.toFun x)) K ∧ RightInverse
    (mfderiv STModel STModel C.invFun (C.toFun x)) K ∧ Bijective K at inv
  rw [eq] at inv
  refine ⟨(congrArg J (m.2 x X).1).symm.trans (inv.1 _),?_⟩
  intro u v
  have met:H.g x (J u) (J v)=chartB P.actualMPFullNativeMetric (C.toFun x) (K (J u)) (K (J v)):=
    ((m.2 x X).2.1 (J u) (J v)).trans ((P.mp_actual_marked_public_model_on_same_original_region (C.mapsTo X)
      (K (J u)) (K (J v)) (Real.cos θ) (Real.sin θ)).1)
  exact met.trans (by rw [eq,inv.2.1 u,inv.2.1 v])

theorem mp_actual_any_matched_original_exterior_reads_the_total_mass_of_its_real_poles
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (hk:0<k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C):
    ReadsRestMassAt H (∑i:Fin k,P.mass i) α := by
  obtain ⟨r,r0,K,_,Mono⟩:=mp_actual_native_metric_reads_full_rest_monopole_far P
  let R:=max r (1+∑i:Fin k,‖P.mpActualEuclideanCenter i‖)
  have rp:0<R:=r0.trans_le (le_max_left _ _)
  have bounds (i:Fin k):‖P.mpActualEuclideanCenter i‖≤R:=by
    have v:=Finset.single_le_sum (f:=fun j:Fin k=>‖P.mpActualEuclideanCenter j‖) (fun j _=>norm_nonneg _) (Finset.mem_univ i)
    exact v.trans ((le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _))
  have Q:restTail R⊆MPregion P:=by
    intro z Z i bad
    have coord:spatialOf z=P.mpActualEuclideanCenter i:=congrArg (fun v:Spatial=>(WithLp.toLp 2 v:SpaceModel)) bad
    exact (not_lt_of_ge (bounds i)) (coord ▸ Z)
  have so:IsOpen (restTail R):=isOpen_lt continuous_const
    ((WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i=>(axisRead i.succ).continuous)).norm
  let O:=H.outside∩C.toFun ⁻¹' restTail R
  have o:IsOpen O:=C.smooth.continuousOn.isOpen_inter_preimage H.actualOutside_isOpen so
  let L:ChartDiffeo (restTail R) O:=
   {toFun:=C.invFun,invFun:=C.toFun,
    mapsTo:=fun x X=>⟨C.mapsInv (Q X),by change C.toFun (C.invFun x)∈restTail R;rw [C.right_inv (Q X)];exact X⟩,
    mapsInv:=fun _ X=>X.2,left_inv:=fun _ X=>C.right_inv (Q X),right_inv:=fun _ X=>C.left_inv X.1,
    smooth:=C.inv_smooth.mono Q,inv_smooth:=C.smooth.mono inter_subset_left}
  obtain ⟨B,esc⟩:=P.mp_actual_raw_stationary_normalization_forces_unbounded_space_in_every_matched_chart H hk α θ C m R
  refine ⟨m.1,R,rp,O,o,inter_subset_left,max H.R B,le_max_left _ _,?_,L,?_,?_⟩
  · intro x X
    let q:H.FarLabel:=⟨x,(le_max_left H.R B).trans_lt X⟩
    have Hx:H.selectedEnd.ι x∈H.outside:=by
      change H.selectedEnd.ι q.val∈H.outside
      rw [←H.actualTailCut_val q];exact (H.actualTailCut q).val.property
    exact ⟨Hx,esc x ((le_max_right H.R B).trans_lt X)⟩
  · intro x X
    exact (P.mp_actual_matching_exterior_real_inverse_rest_chart_reads_same_T_and_metric H α θ C m x (Q X)).1
  · intro ε ε0
    refine ⟨max R (K/ε),le_max_left _ _,?_⟩
    intro z Z i j
    have ZR:z∈restTail R:=(le_max_left R (K/ε)).trans_lt Z
    have zp:0<‖spatialOf z‖:=rp.trans ZR
    have same:=(P.mp_actual_matching_exterior_real_inverse_rest_chart_reads_same_T_and_metric H α θ C m z (Q ZR)).2 (eAxis i) (eAxis j)
    change ‖spatialOf z‖*|H.g (C.invFun z) (mfderiv STModel STModel C.invFun z (eAxis i))
      (mfderiv STModel STModel C.invFun z (eAxis j))-decayMonopole (∑i:Fin k,P.mass i) z i j|<ε
    rw [same,chartB_axes]
    have h:=Mono z ((le_max_left r _).trans_lt ZR) i j
    have bound:=mul_le_mul_of_nonneg_left h zp.le
    rw [show ‖spatialOf z‖*(K/‖spatialOf z‖^2)=K/‖spatialOf z‖ by field_simp] at bound
    exact bound.trans_lt ((div_lt_iff₀ zp).mpr (by
      have p:K/ε<‖spatialOf z‖:=(le_max_right R (K/ε)).trans_lt Z
      rw [mul_comm]
      exact (div_lt_iff₀ ε0).mp p))
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_matching_exterior_real_inverse_rest_chart_reads_same_T_and_metric
#print axioms EMClassification.MPCenters.mp_actual_any_matched_original_exterior_reads_the_total_mass_of_its_real_poles
