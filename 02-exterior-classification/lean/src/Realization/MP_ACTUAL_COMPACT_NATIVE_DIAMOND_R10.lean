import TOD2_REALIZATION_MP_ACTUAL_PIECE_CLOCK_PUNCTURE_PRICE_R9

/-! Actual compact diamonds in the same punctured MP manifold:
the enclosing compact set is built in the true Cartesian product
and then lifted into the original native open subtype. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Metric
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def actualMPAssembleCartesian (a:ℝ×Spatial) : E :=
  a.1 • eAxis 0+∑i:Ix3,a.2 i • eAxis i.succ

theorem actual_mp_assemble_cartesian_is_continuous :
    Continuous actualMPAssembleCartesian :=
  (continuous_fst.smul continuous_const).add
    (continuous_finsetSum _ (fun i _=>((continuous_apply i).comp continuous_snd).smul continuous_const))

theorem actual_mp_assemble_cartesian_reads_both_true_coordinates (a:ℝ×Spatial) :
    axisRead 0 (actualMPAssembleCartesian a)=a.1∧
    normMPNativeSpatialProjection (actualMPAssembleCartesian a)=a.2 := by
  constructor
  · unfold actualMPAssembleCartesian
    simp [axisRead,eAxis,fun i:Ix3=>Ne.symm (Fin.succ_ne_zero i)]
  · funext j
    change (actualMPAssembleCartesian a) j.succ=a.2 j
    simp [actualMPAssembleCartesian,eAxis,Fin.succ_ne_zero,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

theorem actual_mp_assemble_cartesian_recovers_same_original_point (z:E) :
    actualMPAssembleCartesian (axisRead 0 z,normMPNativeSpatialProjection z)=z := by
  unfold actualMPAssembleCartesian
  exact (Fin.sum_univ_succ (fun i:Ix4=>z i • eAxis i)).symm.trans (sum_smul_eAxis z)

theorem actual_mp_manifold_same_causal_word_spatial_distance
    (P:MPCenters k) (D:Set P.actualMPExteriorOpen) (x y:D)
    (h:CausalIn P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D x y) :
    let T:=fun z:D=>axisRead 0 z.val.val
    let Y:=fun z:D=>normMPNativeSpatialProjection z.val.val
    T x≤T y∧dist (Y x) (Y y)≤T y-T x := by
  intro T Y
  change Relation.ReflTransGen
    (CausalPieceIn P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D) x y at h
  induction h with
  | refl => simp
  | @tail a b _ H ih =>
      have Q:=P.actual_mp_manifold_same_piece_pays_clock_and_inverse_radii D a b H
      refine ⟨ih.1.trans Q.1,?_⟩
      have qb : dist (Y a) (Y b)≤T b-T a := by
        rw [dist_comm,dist_eq_norm]
        exact Q.2.1
      linarith only [dist_triangle (Y x) (Y a) (Y b),ih.2,qb]

theorem actual_mp_manifold_same_diamond_in_true_compact_slab
    (P:MPCenters k) (D:Set P.actualMPExteriorOpen) (DI:∀x:P.actualMPExteriorOpen,x∈D) :
    ∀x y:D,∃V:Set D,IsCompact V∧∀z:D,
      CausalIn P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D x z →
      CausalIn P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D z y →z∈V := by
  intro x y
  let G:=P.actualMPManifoldExteriorMetric
  let N:=P.actualMPManifoldExteriorObserver
  let T:=fun z:D=>axisRead 0 z.val.val
  let Y:=fun z:D=>normMPNativeSpatialProjection z.val.val
  let B:=T y-T x
  by_cases H:T x≤T y
  swap
  · refine ⟨∅,isCompact_empty,fun z A C=>?_⟩
    exact (H ((P.actual_mp_manifold_same_causal_word_spatial_distance D x z A).1.trans
      (P.actual_mp_manifold_same_causal_word_spatial_distance D z y C).1)).elim
  let K:=normMPActualExteriorSlabCore P (Y x) B
  let W: Set (ℝ×Spatial) := Icc (T x) (T y) ×ˢ K
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp
    (isCompact_Icc.prod (norm_MP_actual_exterior_slab_core_compact P (Y x) B))
  have K0 (a:Spatial) (A:a∈K) : ∀i,a≠P.center i :=
    norm_MP_actual_exterior_slab_core_contains_no_puncture P (Y x) B (sub_nonneg.mpr H)
      (P.actual_mp_exterior_in_original_spatial_model x.val) a A
  have mem (a:W) : actualMPAssembleCartesian a.val∈P.actualMPExteriorOpen := by
    change normMPNativeSpatialProjection (actualMPAssembleCartesian a.val)∉range P.center
    rw [(actual_mp_assemble_cartesian_reads_both_true_coordinates a.val).2]
    rintro ⟨i,I⟩
    exact K0 _ a.property.2 i I.symm
  let f:W→D:=fun a=>⟨⟨actualMPAssembleCartesian a.val,mem a⟩,DI _⟩
  have fc : Continuous f :=
    ((actual_mp_assemble_cartesian_is_continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  refine ⟨range f,isCompact_range fc,?_⟩
  intro z A C
  have S := actual_causal_diamond_is_in_same_clock_scalar_slab G N D T
    (fun (i:Fin k) z=>(mpActualAmbientRadius (P.center i) (Y z))⁻¹)
    (fun i=>1/(P.mass i)^2) (fun i=>by positivity)
    (fun a b h=>(P.actual_mp_manifold_same_piece_pays_clock_and_inverse_radii D a b h).1)
    (fun i a b h=>(P.actual_mp_manifold_same_piece_pays_clock_and_inverse_radii D a b h).2.2 i)
    x y z A C
  have Z := P.actual_mp_manifold_same_causal_word_spatial_distance D x z A
  have kZ:Y z∈K := by
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_comm]
      exact Z.2.trans (sub_le_sub_right S.1.2 _)
    · apply mem_iInter.mpr
      intro i
      let r:=mpActualAmbientRadius (P.center i) (Y z)
      let r₀:=mpActualAmbientRadius (P.center i) (Y x)
      have rp:0<r :=
        (norm_MP_actual_ambient_radius_smooth_away _ _ (P.actual_mp_exterior_in_original_spatial_model z.val i)).2
      have r₀p:0<r₀ :=
        (norm_MP_actual_ambient_radius_smooth_away _ _ (P.actual_mp_exterior_in_original_spatial_model x.val i)).2
      have Kp : 0<r₀⁻¹+(1/(P.mass i)^2)*B :=
        add_pos_of_pos_of_nonneg (inv_pos.mpr r₀p) (mul_nonneg (by positivity) (sub_nonneg.mpr H))
      change (r₀⁻¹+(1/(P.mass i)^2)*B)⁻¹≤r
      exact (inv_le_comm₀ Kp rp).2 (S.2 i)
  exact ⟨⟨(T z,Y z),S.1,kZ⟩,Subtype.ext (Subtype.ext
    (actual_mp_assemble_cartesian_recovers_same_original_point _))⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_assemble_cartesian_is_continuous
#print axioms EMClassification.MPCenters.actual_mp_assemble_cartesian_reads_both_true_coordinates
#print axioms EMClassification.MPCenters.actual_mp_assemble_cartesian_recovers_same_original_point
#print axioms EMClassification.MPCenters.actual_mp_manifold_same_causal_word_spatial_distance
#print axioms EMClassification.MPCenters.actual_mp_manifold_same_diamond_in_true_compact_slab
