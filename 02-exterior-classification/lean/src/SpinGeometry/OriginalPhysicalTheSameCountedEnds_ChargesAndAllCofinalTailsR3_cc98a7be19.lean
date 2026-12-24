import C30RSeatSpin.OriginalPhysicalTheActualOldCutoffEnergyOnItsOwnInnerEndsPaysTheOriginalADMWithoutAnyExtraEndChartsR3
import TOD2_C30R_ACTUAL_THE_TRUE_CLOSED_CORE_OF_THE_OPEN_ORIGINAL_ENDS_GIVES_THE_OLD_MAXIMAL_GRAPH_ITS_OWN_UNIT_NORMAL_MASS_AND_BOTH_SIGNED_CHARGES_M423

/-! Keep the single old maximal-section foliation and true ADM end.
Its original counted end family carries the intrinsic cutoff payment:
it does not require each true physical end room to occur literally
as one of the old measure atlas's chosen center charts. The section
normal, original sign, and every open cofinal set remain unchanged. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
local notation "E" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


structure RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (I : Type*) [Fintype I] where
  P : I→RestMassActualEscapingCollar K.atlas
  pay : letI : MeasurableSpace (OrbitSpace H.flow H.outside) := borel _
    letI : BorelSpace (OrbitSpace H.flow H.outside) := ⟨rfl⟩
    letI : Nonempty (OrbitSpace H.flow H.outside) := ⟨K.p⟩
    letI : SecondCountableTopology (OrbitSpace H.flow H.outside) := H.actualOutsideOrbitSecondCountable
    ∀ i,RestMassActualOriginalInnerCutoffPrice (P i) K.N
  separate : Pairwise (fun i j=>Disjoint (P i).U (P j).U)
  outsideDisjoint : ∀ i,Disjoint {x|x∈(K.atlas.chart K.p).source ∧ K.late.R<‖(K.atlas.chart K.p) x‖} (P i).U
  deep : ∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y
  compactCore : ∀ r>K.late.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
    IsCompact {x|¬(x∈(K.atlas.chart K.p).source ∧ r<‖(K.atlas.chart K.p) x‖) ∧
      ∀ i,¬(x∈(P i).U ∧ b i<(P i).σ x)}

theorem RestMassActualOneGraphNativeADMBook.counted_physical_ends_nonempty_with_their_same_intrinsic_cutoff_core
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {I : Type*} [Fintype I] (ends : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs K I) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u → Nonempty I := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro us
  by_cases hh : Nonempty I
  · exact hh
  have eliminate (i : I) : False := hh ⟨i⟩
  let eGraph := K.atlas.chart K.p
  have noInner (r : ℝ) (hr : K.late.R<r) :
      IsCompact {x|¬(x∈eGraph.source ∧ r<‖eGraph x‖)} := by
    have core := ends.compactCore (r+1) (hr.trans (lt_add_of_pos_right r zero_lt_one))
      (fun _=>0) (fun i=>(eliminate i).elim)
    have isOpenTail : IsOpen {x|x∈eGraph.source ∧ r<‖eGraph x‖} :=
      eGraph.continuousOn.norm.isOpen_inter_preimage eGraph.open_source isOpen_Ioi
    apply core.of_isClosed_subset isOpenTail.isClosed_compl
    intro x hx
    refine ⟨?_,fun i=>(eliminate i).elim⟩
    intro h
    exact hx ⟨h.1,(lt_add_of_pos_right r zero_lt_one).trans h.2⟩
  exact (K.original_horizon_excludes_no_inner_ends tag cut noInner us).elim

theorem kn_actual_the_original_counted_end_cutoffs_and_closed_compact_remainders_yield_all_old_cofinal_tails_and_the_same_positive_adm_mass_and_dyonic_phase
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {k:ℕ} {u:OrbitSpace H.flow H.outside→ℝ} {e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K:RestMassActualOneGraphNativeADMBook H τ D u e) (tag:K.hasNativeWindows)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends:RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs K (Fin k)):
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
  have inh := RestMassActualOneGraphNativeADMBook.counted_physical_ends_nonempty_with_their_same_intrinsic_cutoff_core K tag cut ends uc
  letI : Nonempty (Fin k) := inh
  obtain ⟨_,_,pos,native⟩ :=
    K.mass_positive_from_its_real_inner_cutoff_energies_and_actual_closed_compact_remainders
      ends.P ends.pay ends.separate ends.outsideDisjoint ends.deep ends.compactCore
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

theorem kn_actual_the_same_old_maximal_graph_and_counted_physical_cutoff_prices_supply_its_real_observer_positive_adm_and_all_actual_cofinal_tails
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k : ℕ} {u : OrbitSpace H.flow H.outside→ℝ} {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : K.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (ends : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs K (Fin k)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let σ := fun q=>D.product (u q,q)
    let κ := fun q=>(σ q).val
    let Inn := fun i=>knActualTrueOpenPhysicalInnerTail (ends.P i)
    let Out := knActualTrueOpenOriginalOuterTail e (max K.late.R D.productRadius)
    let r := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let Qe := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let C := ((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    ContMDiff CutModel RModel ∞ u →
    (∀q,H.actualOrbitProjection (σ q)=q) ∧ ContMDiff CutModel STModel ∞ σ ∧
    (∃ n:(q:OrbitSpace H.flow H.outside)→TVec (κ q),
      (∀q,H.g (κ q) (n q) (n q)= -1) ∧
      (∀q,-H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q)=K.N q ∧
        -(H.g (κ q) (D.a⁻¹ • H.T (κ q)) (n q))∈Ioo (0:ℝ) 1) ∧
      ∀q i,H.g (κ q) (n q) (mfderiv NativeSpaceModel STModel (κ∘(K.atlas.chart q).symm)
        ((K.atlas.chart q) q) (endUnitAxis i))=0) ∧
    Nonempty (Fin k) ∧ 0<D.sameADMMass ∧
    (∀i,Antitone (Inn i)) ∧ Antitone Out ∧ (∀i n,IsOpen (Inn i n)) ∧ (∀n,IsOpen (Out n)) ∧
    (∀i n,(Inn i n).Nonempty) ∧ (∀i j,i≠j→∀n,Disjoint (Inn i n) (Inn j n)) ∧
    (∀n,IsCompact ((⋃i,Inn i n)∪Out n)ᶜ) ∧
    (∀z:ℝ,∃n,∀q∈Out n,z<knActualPhysicalOriginalRadialPotential H D q) ∧
    ∃θ:ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase C ∧
      Qe=D.sameADMMass*Real.sqrt (Complex.normSq C)*Real.cos θ ∧
      Qm=D.sameADMMass*Real.sqrt (Complex.normSq C)*Real.sin θ := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro σ κ Inn Out r far Qe Qm C ud
  obtain ⟨inh,mp,native,tradeI,tradeO,openI,openO,lives,dis,core,high,phase⟩ :=
    kn_actual_the_original_counted_end_cutoffs_and_closed_compact_remainders_yield_all_old_cofinal_tails_and_the_same_positive_adm_mass_and_dyonic_phase H D K tag cut ends ud
  obtain ⟨n,unit,lapse,orth⟩ :=
    kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section H D K tag ud
  refine ⟨fun q=>D.orbit _ _,D.productSmooth.comp (ud.prodMk contMDiff_id),
    ⟨n,unit,?_,orth⟩,inh,mp,tradeI,tradeO,openI,openO,lives,dis,core,high,phase⟩
  intro q
  exact ⟨lapse q,(lapse q).symm ▸ native q⟩

#print axioms RestMassActualOneGraphNativeADMBook.counted_physical_ends_nonempty_with_their_same_intrinsic_cutoff_core
#print axioms kn_actual_the_original_counted_end_cutoffs_and_closed_compact_remainders_yield_all_old_cofinal_tails_and_the_same_positive_adm_mass_and_dyonic_phase
#print axioms kn_actual_the_same_old_maximal_graph_and_counted_physical_cutoff_prices_supply_its_real_observer_positive_adm_and_all_actual_cofinal_tails
end
end EMClassification.Tod3.Recovery
