
import TOD2_REALIZATION_KN_ACTUAL_METRIC_UNIFORM_REST_MASS_TARGET_PRICE_R2
import TOD2_REALIZATION_KN_ACTUAL_REST_TAIL_IN_SAME_METRIC_AND_CUT_ROOMS_R6_M1
import TOD2_REALIZATION_ACTUAL_CARTESIAN_SMOOTH_INVERSE_CHART_FROM_SUBTYPE_R2

/-! The published mass and normalization are obtained from the
specified original marked cut and the actual open stationary chart. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_same_marked_original_end_pays_published_unit_rest_mass
    (P:Parameters) (H:ClassificationInput (M:=M) (S:=S))
    (f:knActualShiftedFourCartesianOpen P→M) (Fo:IsOpenEmbedding f)
    (D:H.outside=range f) (J:knActualShiftedFourCartesianOpen P→E≃L[ℝ]E)
    (T:∀z,H.T (f z)=J z (eAxis 0))
    (G:∀z:knActualShiftedFourCartesianOpen P,knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹)≠0→
      ∀u v:E,H.g (f z) (J z u) (J z v)=chartB (knActualCompactWrittenMetric P) z.val u v)
    (ρ τ R:ℝ) (hρ:0≤ρ)
    (Mark:∀x:SpaceModel,R<‖x‖→∃y:knActualShiftedFourCartesianOpen P,
      y.val=originalActualAffineCartesianTimeSlice τ x∧H.selectedEnd.ι x=f y)
    (C:ChartDiffeo (range f) (knActualShiftedFourCartesianOpen P:Set E))
    (C₀:∀z:knActualShiftedFourCartesianOpen P,C.toFun (f z)=z.val∧C.invFun z.val=f z)
    (C₁:∀z:knActualShiftedFourCartesianOpen P,∀u:E,
      (mfderiv STModel STModel C.invFun z.val u:E)=J z u) :
    ReadsRestMassAt H P.M 1 := by
  obtain ⟨r,r₁,_,Z⟩:=kn_actual_one_cofinal_rest_tail_stays_in_entire_native_regular_room P ρ τ (max H.R R) hρ
  have r0:0<r:=zero_lt_one.trans_le ((le_max_left _ _).trans r₁)
  have hr:H.R≤r:=((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans r₁)
  have rR:R≤r:=((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans r₁)
  have rr (x:SpaceModel):spatialOf (originalActualAffineCartesianTimeSlice τ x)=x:=
    (kn_actual_shifted_Cartesian_spatial_projection_is_published _).symm.trans
      (kn_actual_cartesian_projection_of_same_axes τ x 0).2.2
  have Norm : NormalizesAtEnd H 1:=by
    refine ⟨zero_lt_one,fun ε ε₀=>?_⟩
    obtain ⟨q,qr,Q⟩:=kn_actual_same_written_axes_have_source_epsilon_r_mass_and_time P r ε ε₀
    refine ⟨q,hr.trans qr,fun x X=>?_⟩
    obtain ⟨y,Y,I⟩:=Mark x (rR.trans_lt (qr.trans_lt X))
    have Y₀:spatialOf y.val=x:=by rw [Y,rr]
    have Y₁:y.val∈restTail r:=by change r<‖spatialOf y.val‖; rw [Y₀]; exact qr.trans_lt X
    have Y₂:q<‖spatialOf y.val‖:=by rw [Y₀]; exact X
    change |H.g (H.selectedEnd.ι x) ((1:ℝ) • H.T _) ((1:ℝ) • H.T _)+1|<ε
    rw [I,one_smul,T y,G y (Z _ Y₁).2.2.1,chartB_axes]
    exact (Q _ Y₂).2
  have topo : Continuous spatialOf:=knActualCartesianSpatialCL.continuous.congr
    kn_actual_shifted_Cartesian_spatial_projection_is_published
  let O:=range f∩C.toFun ⁻¹' restTail r
  have O₀:IsOpen O:=C.smooth.continuousOn.isOpen_inter_preimage Fo.isOpen_range
    (isOpen_lt continuous_const topo.norm)
  let B:ChartDiffeo (restTail r) O:=
    {toFun:=C.invFun,invFun:=C.toFun,
     mapsTo:=fun z h=>⟨C.mapsInv (Z z h).1,by
       change C.toFun (C.invFun z)∈restTail r
       rw [C.right_inv (Z z h).1]; exact h⟩,
     mapsInv:=fun _ h=>h.2,
     left_inv:=fun z h=>C.right_inv (Z z h).1,
     right_inv:=fun _ h=>C.left_inv h.1,
     smooth:=C.inv_smooth.mono (fun z h=>(Z z h).1),
     inv_smooth:=C.smooth.mono inter_subset_left}
  refine ⟨Norm,r,r0,O,O₀,fun _ x=>D.symm ▸ x.1,r,hr,?_,B,?_,?_⟩
  · intro x X
    obtain ⟨y,Y,I⟩:=Mark x (rR.trans_lt X)
    rw [I]
    refine ⟨mem_range_self _,?_⟩
    change C.toFun (f y)∈restTail r
    rw [(C₀ y).1]
    change r<‖spatialOf y.val‖
    rw [Y,rr x]
    exact X
  · intro z X
    let y:knActualShiftedFourCartesianOpen P:=⟨z,(Z z X).1⟩
    change mfderiv STModel STModel C.invFun y.val (eAxis 0)=(1:ℝ) • H.T (C.invFun y.val)
    let tt (x:M):E:=H.T x
    have tr : tt (C.invFun y.val)=J y (eAxis 0) :=
      (congrArg tt (C₀ y).2).trans (T y)
    exact (C₁ y (eAxis 0)).trans (tr.symm.trans (one_smul ℝ (tt (C.invFun y.val))).symm)
  · intro ε ε₀
    obtain ⟨r₂,h,Q⟩:=kn_actual_same_written_axes_have_source_epsilon_r_mass_and_time P r ε ε₀
    refine ⟨r₂,h,fun z X i j=>?_⟩
    have X₀:z∈restTail r:=h.trans_lt X
    let y:knActualShiftedFourCartesianOpen P:=⟨z,(Z z X₀).1⟩
    change ‖spatialOf y.val‖*|H.g (C.invFun y.val)
      (mfderiv STModel STModel C.invFun y.val (eAxis i))
      (mfderiv STModel STModel C.invFun y.val (eAxis j))-decayMonopole P.M y.val i j|<ε
    let g₀ (x:M) (u v:E):ℝ:=H.g x u v
    let di (k:Ix4):E:=mfderiv STModel STModel C.invFun y.val (eAxis k)
    have slots : g₀ (C.invFun y.val) (di i) (di j)=knActualCompactWrittenMetric P y.val i j :=
      (congrArg (fun x:M=>g₀ x (di i) (di j)) (C₀ y).2).trans
        ((congrArg₂ (g₀ (f y)) (C₁ y (eAxis i)) (C₁ y (eAxis j))).trans
          ((G y (Z _ X₀).2.2.1 (eAxis i) (eAxis j)).trans (chartB_axes _ _ _ _)))
    exact (congrArg (fun t:ℝ=>‖spatialOf y.val‖*|t-decayMonopole P.M y.val i j|) slots).le.trans_lt
      ((Q _ X).1 i j)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_marked_original_end_pays_published_unit_rest_mass
