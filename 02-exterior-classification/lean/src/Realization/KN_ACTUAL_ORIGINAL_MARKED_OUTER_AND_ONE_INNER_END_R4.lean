
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_INGOING_EXACT_ORBIT_ENDS_R6
import TOD2_REALIZATION_KN_ACTUAL_SAME_MARKED_CUT_CARTESIAN_AND_COFINAL_TUBE_R2
import TOD2_REALIZATION_ACTUAL_MARKED_ORBIT_END_CO_FINAL_TRANSPORT

/-! The plus side of the actual KN stationary cylinder is the
distinguished end of the same marked Cartesian cut. Exactly one
original topological end remains, with no additional labels. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_marked_cartesian_tail_selects_exactly_one_inner_end
    (P:Parameters) (lo hi τ R:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let D:=range (exteriorIncl e)
    let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
    let b:=(knActualCartesianWrite P).symm
    ∀ι:SpaceModel→Space e,
      (∀x:SpaceModel,R<‖x‖→∃w:knActualShiftedFourCartesianOpen P,
        w.val=originalActualAffineCartesianTimeSlice τ x∧ι x=exteriorIncl e (b w))→
      ∃out:TopologicalEnd (OrbitSpace φ D),IsDistinguishedOrbitEnd φ D ι out∧
        Nonempty (Fin 1≃InnerEnds φ D out) := by
  intro e D φ b ι I
  let Y:=Ioi (outer P)×KNUnitDirection
  let C:=ℝ×KNUnitDirection
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let _ : ConnectedSpace KNUnitDirection:=kn_actual_native_unit_direction_is_connected
  let A:(ℝ×Y)≃ₜD:=originalActualOpenEmbeddingRangeHomeomorph
    (exteriorIncl e) (original_exterior_openEmbedding e)
  have sh (t:ℝ) (x:ℝ×Y):φ.eval t (A x).val=(A (t+x.1,x.2)).val:=by
    change knOriginalOnlyIngoingStationaryShift P lo hi hl hh t (exteriorIncl e x)=
      exteriorIncl e (t+x.1,x.2)
    rw [kn_actual_ingoing_glued_stationary_reads_exterior]
    exact congrArg (exteriorIncl e) (Prod.ext (add_comm x.1 t) rfl)
  let j: Y≃ₜC:=(knActualNativeRadialLogHomeomorph P).prodCongr (Homeomorph.refl KNUnitDirection)
  let H:OrbitSpace φ D≃ₜC:=(actualOriginalStationaryProductOrbitHomeomorph φ D A sh).trans j
  obtain ⟨B,Bs⟩:=actual_complete_real_cylinder_has_two_literal_ends KNUnitDirection
  let j₀:Option (Fin 1)≃Bool:=by
    refine {toFun:=Option.isNone,invFun:=fun b=>cond b none (some 0),left_inv:=?_,right_inv:=?_}
    · rintro (_|c)
      · rfl
      · have Q:c=0:=Subsingleton.elim _ _
        subst c
        rfl
    · intro b
      cases b <;> rfl
  let J:=j₀.trans B
  refine ⟨actualOriginalEndUnderNativeHomeo H.symm (J none),?_,
    actual_native_orbit_inner_ends_are_original_nonouter_labels φ D H J⟩
  apply actual_native_orbit_end_same_far_map_is_distinguished
  intro K
  obtain ⟨d,hd⟩:=K.property.bddAbove_image (continuous_fst.abs:Continuous (fun y:C=>|y.1|)).continuousOn
  obtain ⟨n,N₀⟩:=exists_nat_gt d
  let W:{U:Set C//IsCompact U}:=⟨actualRealCylinderCore KNUnitDirection n,isCompact_Icc.prod isCompact_univ⟩
  have WK:K.val⊆W.val:=by
    intro y Y₀
    exact ⟨abs_le.mp ((hd (mem_image_of_mem _ Y₀)).trans (by linarith only [N₀])),mem_univ _⟩
  refine ⟨max R (Real.exp ((n:ℝ)+1)+outer P-P.M),fun x X₀=>?_⟩
  obtain ⟨w,W₀,Xw⟩:=I x ((le_max_left _ _).trans_lt X₀)
  let p:D:=A (b w)
  have Q:ι x∈D:=Xw.symm ▸ p.property
  refine ⟨Q,?_⟩
  have ph:(⟨ι x,Q⟩:D)=p:=Subtype.ext Xw
  rw [ph]
  have out:H (Quotient.mk (orbitSetoid φ D) p)=j (b w).2:=by
    change j ((A.symm (A (b w))).2)=_
    rw [A.symm_apply_apply]
  rw [out]
  apply (J none).compatible K W WK
  rw [show (J none).side W=(B true).side W from rfl,Bs true n]
  have rx : (b w).2.1.val=‖x‖+P.M:=by
    rw [(kn_actual_Cartesian_write_reads_time_radius_sphere P w).2.1,W₀,
      (kn_actual_cartesian_projection_of_same_axes τ x 0).2.2]
  have X₁:Real.exp ((n:ℝ)+1)+outer P-P.M<‖x‖:=(le_max_right _ _).trans_lt X₀
  have X₂:Real.exp ((n:ℝ)+1)<(b w).2.1.val-outer P:=by rw [rx];linarith only [X₁]
  refine ⟨?_,mem_univ _⟩
  change (n:ℝ)+1<Real.log ((b w).2.1.val-outer P)
  have Q₀:=Real.strictMonoOn_log (Real.exp_pos ((n:ℝ)+1)) (Set.mem_Ioi.mpr (sub_pos.mpr (b w).2.1.property)) X₂
  simpa only [Real.log_exp] using Q₀

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_marked_cartesian_tail_selects_exactly_one_inner_end
