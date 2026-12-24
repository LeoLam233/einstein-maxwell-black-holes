import TOD2_C30R_ACTUAL_DELETING_THE_TRUE_OPEN_DEEP_TAILS_MAKES_ONE_CLOSED_COMPACT_MAXIMAL_GRAPH_CORE_AND_PAYS_THE_SAME_PHYSICAL_ADM_MASS_AND_CHARGE_UNITS_M419
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INPUT_ITSELF_CALIBRATES_ONE_ANGLE_TWO_PHYSICAL_CHARGES_THE_REAL_PHI_OVER_U_LIMIT_AND_THE_MASS_ON_THE_SAME_ORIGINAL_INFINITY_M39

/-! §§7–9. Use the *old* maximal graph exactly once to read its positive
ADM mass and all physical inner end names. Its exhaustion provides the
same open cofinal sets used by the later transformed graph, on the
unchanged quotient; neither lapse is substituted for the other. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualTrueOpenPhysicalInnerTail {Q:Type*} [TopologicalSpace Q] {A:ActualSpatialMetricAtlas Q}
    (P:RestMassActualEscapingCollar A) (n:ℕ):Set Q:={x|x∈P.U ∧ P.base+(n:ℝ)<P.σ x}

def knActualTrueOpenOriginalOuterTail {Q:Type*} [TopologicalSpace Q]
    (e:OpenPartialHomeomorph Q SpaceModel) (R:ℝ) (n:ℕ):Set Q:={x|x∈e.source ∧ R+(n:ℝ)<‖e x‖}

theorem kn_actual_the_original_open_end_decomposition_with_closed_compact_remainders_gives_all_named_tails_the_positive_original_ADM_mass_and_the_same_physical_charge_phase
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u:OrbitSpace H.flow H.outside→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u e) (tag:K.hasNativeWindows)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualFinitePhysicalGraphEndsWithClosedCore K (Fin k)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let I:=fun i=>knActualTrueOpenPhysicalInnerTail (ends.P i)
    let R:=max K.late.R D.productRadius
    let O:=knActualTrueOpenOriginalOuterTail e R
    let s:=max D.cutRadius 0+1
    let F:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (F.twoForm true) τ F.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (F.twoForm false) τ F.orientation s
    let c:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    ContMDiff CutModel RModel ∞ u →
    Nonempty (Fin k) ∧ 0<D.sameADMMass ∧ (∀q,0<K.N q ∧ K.N q<1) ∧
    (∀i,Antitone (I i)) ∧ Antitone O ∧ (∀i n,IsOpen (I i n)) ∧ (∀n,IsOpen (O n)) ∧
    (∀i n,(I i n).Nonempty) ∧ (∀i j,i≠j→∀n,Disjoint (I i n) (I j n)) ∧
    (∀n,IsCompact ((⋃i,I i n)∪O n)ᶜ) ∧
    (∀z:ℝ,∃n,∀q∈O n,z<knActualPhysicalOriginalRadialPotential H D q) ∧
    ∃θ:ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase c ∧
      Qe=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.cos θ ∧
      Qm=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.sin θ := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro I R O s F Qe Qm c uc
  have sc:D.cutRadius<s:=(le_max_left ..).trans_lt (lt_add_one _)
  have sp:0<s:=(le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨inh,pos,native,_⟩:=K.exact_units_from_any_finite_physical_open_ends_with_their_closed_core tag cut ends s sc sp uc
  have openI(i:Fin k)(n:ℕ):IsOpen (I i n):=by
    let P:=ends.P i
    change IsOpen (P.U∩P.σ⁻¹' Ioi (P.base+(n:ℝ)))
    have cc:ContinuousOn P.σ P.U:=fun x hx=>(P.written_coordinate_continuous_at_actual_point x hx).continuousWithinAt
    exact cc.isOpen_inter_preimage P.openU isOpen_Ioi
  have openO(n:ℕ):IsOpen (O n):=e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
  refine ⟨inh,pos,native,?_,?_,openI,openO,?_,?_,?_,?_,?_⟩
  · intro i n m h x hx
    change x∈(ends.P i).U ∧ (ends.P i).base+(n:ℝ)<(ends.P i).σ x
    exact ⟨hx.1,(add_le_add_right (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr h) _).trans_lt hx.2⟩
  · intro n m h x hx
    exact ⟨hx.1,(add_le_add_right (show (n:ℝ)≤(m:ℝ) from Nat.cast_le.mpr h) _).trans_lt hx.2⟩
  · intro i n
    obtain ⟨x,hx,big⟩:=ends.deep i ((ends.P i).base+(n:ℝ)+1)
    exact ⟨x,hx,(lt_add_one _).trans_le big⟩
  · intro i j ne n
    exact (ends.separate ne).mono (fun _ h=>h.1) (fun _ h=>h.1)
  · intro n
    let a:=fun i:Fin k=>(ends.P i).base+(n:ℝ)+1
    have baseR:K.late.R≤R:=le_max_left _ _
    have rr:K.late.R<R+(n:ℝ)+1:=by linarith only [baseR,Nat.cast_nonneg (α:=ℝ) n]
    have ab(i:Fin k):(ends.P i).base≤a i:=by dsimp [a];linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have C:=ends.compactCore (R+(n:ℝ)+1) rr a ab
    rw [K.chartEq] at C
    apply C.of_isClosed_subset ((isOpen_iUnion (fun i=>openI i n)).union (openO n)).isClosed_compl
    intro x hx
    constructor
    · rintro ⟨he,hb⟩
      exact hx (Or.inr ⟨he,(lt_add_one _).trans hb⟩)
    · intro i
      rintro ⟨hi,hb⟩
      exact hx (Or.inl (mem_iUnion.mpr ⟨i,hi,(lt_add_one _).trans hb⟩))
  · let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let raw:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential (F.ernst ψ) (restTimeWrittenSlice τ y)).re
    have estimate:=kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds H τ D pos s sc sp
    have high:=kn_actual_a_positive_uniform_cartesian_radial_slope_makes_the_measured_physical_scalar_diverge_on_every_entire_truncated_tail raw D.sameADMMass⁻¹ R (inv_pos.mpr pos) estimate
    intro z
    obtain ⟨n,hn⟩:=high z
    refine ⟨n,?_⟩
    intro q hq
    have qs:q∈e.source:=hq.1
    have qr:R+(n:ℝ)<‖e q‖:=hq.2
    have dp:D.productRadius<‖e q‖:=(le_max_right _ _).trans_lt ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt qr)
    have measured:=kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D (e q) dp
    have exactPoint:=cut (e q) (e.map_source qs)
    rw [e.left_inv qs] at exactPoint
    change z < -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (D.product (0,q)).val)).re
    rw [exactPoint,←measured]
    exact hn (e q) qr
  · obtain ⟨θ,co,si,qe,qm,_⟩:=kn_actual_a_single_original_H_controls_its_physical_infinity_signed_dyonic_charges_and_the_constant_electromagnetic_potential_ratio H τ D pos s sc sp
    exact ⟨θ,Complex.ext co si,qe,qm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_open_end_decomposition_with_closed_compact_remainders_gives_all_named_tails_the_positive_original_ADM_mass_and_the_same_physical_charge_phase
