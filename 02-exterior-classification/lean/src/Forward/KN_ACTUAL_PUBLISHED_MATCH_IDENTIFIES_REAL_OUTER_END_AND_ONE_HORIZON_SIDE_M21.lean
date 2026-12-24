import TOD2_FORWARD_KN_ACTUAL_EVERY_ORIGINAL_STATIONARY_ORBIT_IS_THE_SAME_RADIAL_AND_SKY_LABEL_M21

/-! Starting at the arbitrary original KN match and the actual source
end, identify both genuine orbit ends, including what it means to
approach the unique inner one: every compact set of physical orbits
is avoided on an entire radial collar of the very same BL map. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_any_genuine_public_matching_identifies_both_actual_orbit_ends_and_the_full_horizon_side
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    ∃C:ActualKNForwardMatchedPair H p α θ,∃T:Option (Fin 1)≃TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι (T none)∧
      Nonempty (Fin 1≃InnerEnds H.flow H.outside (T none))∧
      ∀K:{A:Set (OrbitSpace H.flow H.outside) // IsCompact A},∃δ>0,∀z:H.outside,
        (C.toFun z.val).2.1<p.outerRadius+δ→Quotient.mk (orbitSetoid H.flow H.outside) z∈(T (some 0)).side K := by
  obtain ⟨C,esc⟩:=p.kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape H α θ m
  obtain ⟨e,read⟩:=p.kn_actual_same_matched_original_orbit_is_its_genuine_arbitrary_radial_and_sky_pair H α θ C m.2.1.1.ne'
  let K₀:=p.toPhysicalConverse
  let Z:=ℝ×KNUnitDirection
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let _ : ConnectedSpace KNUnitDirection:=kn_actual_native_unit_direction_is_connected
  let j:=(knActualNativeRadialLogHomeomorph K₀).prodCongr (Homeomorph.refl KNUnitDirection)
  let F:=e.trans j
  obtain ⟨B,bs⟩:=actual_complete_real_cylinder_has_two_literal_ends KNUnitDirection
  let w:Option (Fin 1)≃Bool:=by
    refine {toFun:=Option.isNone,invFun:=fun b=>cond b none (some 0),left_inv:=?_,right_inv:=?_}
    · rintro (_|a)
      · rfl
      · have eq:a=0:=Subsingleton.elim _ _;subst a;rfl
    · intro b;cases b <;> rfl
  let b:=w.trans B
  let T:=b.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo F.symm)
  have cover (K:{A:Set Z//IsCompact A}):∃n:ℕ,K.val⊆actualRealCylinderCore KNUnitDirection n:=by
    obtain ⟨d,hd⟩:=K.property.bddAbove_image (continuous_fst.abs:Continuous (fun y:Z=>|y.1|)).continuousOn
    obtain ⟨n,N⟩:=exists_nat_gt d
    refine ⟨n,fun y Y=>⟨abs_le.mp ((hd (mem_image_of_mem _ Y)).trans (by linarith only [N])),mem_univ _⟩⟩
  have written (z:H.outside):(F (Quotient.mk (orbitSetoid H.flow H.outside) z)).1=Real.log ((C.toFun z.val).2.1-p.outerRadius):=by
    change Real.log ((e (Quotient.mk (orbitSetoid H.flow H.outside) z)).1.val-outer K₀)=_
    rw [(read z).1,p.actual_converse_has_published_root]
  refine ⟨C,T,?_,actual_native_orbit_inner_ends_are_original_nonouter_labels H.flow H.outside F b,?_⟩
  · apply actual_native_orbit_end_same_far_map_is_distinguished H.flow H.outside F H.selectedEnd.ι (b none)
    intro K
    obtain ⟨n,N⟩:=cover K
    let W:{A:Set Z//IsCompact A}:=⟨actualRealCylinderCore KNUnitDirection n,isCompact_Icc.prod isCompact_univ⟩
    obtain ⟨R,far⟩:=esc (p.outerRadius+Real.exp ((n:ℝ)+1))
    refine ⟨max H.R R,?_⟩
    intro x X
    let q:H.FarLabel:=⟨x,(le_max_left H.R R).trans_lt X⟩
    have hx:H.selectedEnd.ι x∈H.outside:=by
      change H.selectedEnd.ι q.val∈H.outside
      rw [←H.actualTailCut_val q];exact (H.actualTailCut q).val.property
    let z:H.outside:=⟨H.selectedEnd.ι x,hx⟩
    refine ⟨hx,(b none).compatible K W N ?_⟩
    rw [show (b none).side W=(B true).side W from rfl,bs true n]
    refine ⟨?_,mem_univ _⟩
    change (n:ℝ)+1<(F (Quotient.mk (orbitSetoid H.flow H.outside) z)).1
    rw [written]
    have rad:Real.exp ((n:ℝ)+1)<(C.toFun z.val).2.1-p.outerRadius:=by
      have vv:=far x ((le_max_right H.R R).trans_lt X)
      change Real.exp ((n:ℝ)+1)<(C.toFun (H.selectedEnd.ι x)).2.1-p.outerRadius
      linarith only [vv]
    simpa only [Real.log_exp] using Real.strictMonoOn_log (Real.exp_pos _) ((Real.exp_pos _).trans rad) rad
  · intro K
    let K':=actualEndHomeoPullCompact F.symm K
    obtain ⟨n,N⟩:=cover K'
    let W:{A:Set Z//IsCompact A}:=⟨actualRealCylinderCore KNUnitDirection n,isCompact_Icc.prod isCompact_univ⟩
    refine ⟨Real.exp (-((n:ℝ)+1)),Real.exp_pos _,?_⟩
    intro z Z₀
    change F (Quotient.mk (orbitSetoid H.flow H.outside) z)∈(b (some 0)).side K'
    apply (b (some 0)).compatible K' W N
    rw [show (b (some 0)).side W=(B false).side W from rfl,bs false n]
    refine ⟨?_,mem_univ _⟩
    change (F (Quotient.mk (orbitSetoid H.flow H.outside) z)).1< -((n:ℝ)+1)
    rw [written]
    have positive:0<(C.toFun z.val).2.1-p.outerRadius:=sub_pos.mpr (C.read _ z.property).choose
    have small:(C.toFun z.val).2.1-p.outerRadius<Real.exp (-((n:ℝ)+1)):=by linarith only [Z₀]
    simpa only [Real.log_exp] using Real.strictMonoOn_log positive (Real.exp_pos _) small

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_any_genuine_public_matching_identifies_both_actual_orbit_ends_and_the_full_horizon_side
