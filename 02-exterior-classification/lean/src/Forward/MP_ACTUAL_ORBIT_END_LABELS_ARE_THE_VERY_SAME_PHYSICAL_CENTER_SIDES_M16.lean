import TOD2_FORWARD_MP_ACTUAL_EVERY_TRUE_STATIONARY_ORBIT_IS_ITS_OWN_MATCHED_SPACE_POINT_M16

/-! Transport the particular outer label AND every individual pole into
the orbit end system of the arbitrary matched physical exterior.
A center is not an arbitrary element of the right finite cardinality:
on each compact cut its punctured metric ball lies on the corresponding
literal side. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology Metric ConverseGlue GeodesicPath Tod3.Recovery KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_all_finite_distinct_center_labels_have_their_own_end_sides
    (P:MPCenters k) :
    ∃T:Option (Fin k)≃TopologicalEnd (ActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter),
      ∀K:{A:Set (ActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter) // IsCompact A},
      ∃R:ℝ,∃δ>0,
      (∀x:ActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter,R<‖x.val‖→x∈(T none).side K)∧
      (∀i:Fin k,∀x:ActualMPOriginalCartesianPunctures P.mpActualEuclideanCenter,
        dist x.val (P.mpActualEuclideanCenter i)<δ→x∈(T (some i)).side K) := by
  let p:=P.mpActualEuclideanCenter
  have inj:Injective p:=fun _ _ e=>P.distinct (congrArg (fun z:SpaceModel=>WithLp.ofLp z) e)
  obtain ⟨d,d0,Sep⟩:=actual_MP_finite_center_separation p inj
  let R:=1+∑i:Fin k,(‖p i‖+d)
  have nn (i:Fin k):0≤‖p i‖+d:=add_nonneg (norm_nonneg _) d0.le
  have r0:0≤R:=add_nonneg zero_le_one (Finset.sum_nonneg (fun i _=>nn i))
  have far (i:Fin k):‖p i‖+d≤R:=by
    have h:=Finset.single_le_sum (f:=fun i:Fin k=>‖p i‖+d) (fun j _=>nn j) (Finset.mem_univ i)
    dsimp [R];linarith only [h]
  obtain ⟨T,side⟩:=actual_original_punctured_Cartesian_cut_has_exactly_original_labelled_ends p R d r0 d0 far
    (fun i j h=>(show 2*d≤8*d by linarith only [d0]).trans (Sep i j h))
  refine ⟨T,?_⟩
  intro K
  obtain ⟨n,cover⟩:=actual_mp_Cartesian_annular_core_is_cofinal p R d K.val K.property
  let V:{A:Set (ActualMPOriginalCartesianPunctures p) // IsCompact A}:=
    ⟨actualMPCartesianAnnularCore p R d n,actual_mp_Cartesian_annular_core_is_compact p R d d0 n⟩
  refine ⟨R+(n:ℝ),actualMPCoreHoleRadius d n,actual_mp_core_hole_radius_positive d d0 n,?_,?_⟩
  · intro x X
    have xS:x∈(T none).side V:=(side none n).symm ▸ (show x∈actualMPAnnularTail p R d n none from X)
    exact (T none).compatible K V cover xS
  · intro j x X
    have xS:x∈(T (some j)).side V:=(side (some j) n).symm ▸
      (show x∈actualMPAnnularTail p R d n (some j) from ⟨dist_pos.mpr (x.property j),X⟩)
    exact (T (some j)).compatible K V cover xS

theorem mp_actual_matched_original_stationary_orbit_end_has_each_actual_center_as_labeled
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (α:ℝ) (α0:α≠0)
    (C:ChartDiffeo H.outside (MPregion P))
    (flow:∀(t:ℝ) (x:M),x∈H.outside→C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0)
    (esc:∀b:ℝ,∃R:ℝ,∀x:SpaceModel,R<‖x‖→b<‖actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))‖) :
    ∃T:Option (Fin k)≃TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι (T none)∧
      Nonempty (Fin k≃InnerEnds H.flow H.outside (T none))∧
      ∀K:{A:Set (OrbitSpace H.flow H.outside) // IsCompact A},∃δ>0,∀(j:Fin k) (z:H.outside),
        dist (actualSingleCoulombSpatialProjection (C.toFun z.val)) (P.mpActualEuclideanCenter j)<δ→
        Quotient.mk (orbitSetoid H.flow H.outside) z∈(T (some j)).side K := by
  obtain ⟨L,ad⟩:=P.mp_actual_affine_stationary_chart_identifies_every_true_orbit_with_the_marked_spatial_point H α α0 C flow
  obtain ⟨B,rows⟩:=P.mp_actual_all_finite_distinct_center_labels_have_their_own_end_sides
  let T:=B.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo L.symm)
  refine ⟨T,?_,actual_native_orbit_inner_ends_are_original_nonouter_labels H.flow H.outside L B,?_⟩
  · apply actual_native_orbit_end_same_far_map_is_distinguished H.flow H.outside L H.selectedEnd.ι (B none)
    intro K
    obtain ⟨b,δ,_,out,_⟩:=rows K
    obtain ⟨R,escR⟩:=esc b
    refine ⟨max H.R R,?_⟩
    intro x X
    let q:H.FarLabel:=⟨x,(le_max_left _ _).trans_lt X⟩
    have hx:H.selectedEnd.ι x∈H.outside:=by
      change H.selectedEnd.ι q.val∈H.outside
      rw [←H.actualTailCut_val q]
      exact (H.actualTailCut q).val.property
    refine ⟨hx,out _ ?_⟩
    rw [ad]
    exact escR x ((le_max_right _ _).trans_lt X)
  · intro K
    obtain ⟨_,δ,d0,_,inner⟩:=rows (actualEndHomeoPullCompact L.symm K)
    refine ⟨δ,d0,?_⟩
    intro j z X
    have h:dist (L (Quotient.mk (orbitSetoid H.flow H.outside) z)).val (P.mpActualEuclideanCenter j)<δ:=by rwa [ad]
    exact inner j _ h
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_all_finite_distinct_center_labels_have_their_own_end_sides
#print axioms EMClassification.MPCenters.mp_actual_matched_original_stationary_orbit_end_has_each_actual_center_as_labeled
