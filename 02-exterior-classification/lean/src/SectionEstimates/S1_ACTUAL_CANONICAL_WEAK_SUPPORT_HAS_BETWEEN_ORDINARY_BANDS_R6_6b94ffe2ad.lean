import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_ORDINARY_FACES_PAY_THEIR_OWN_INTRINSIC_CONTACTS_R2
import TOD4_TOD5_S1_ACTUAL_INTRINSIC_ORIGINAL_RIM_CONTACTS_EXCLUDE_THE_SAME_LIFTED_CORNER_TURN_R5
import TOD4_TOD5_S1_ACTUAL_LIFTED_ROUGH_ARC_TURN_TIME_WITH_REAL_SELECTED_DOUBLE_STRATUM_R4_B

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3900000 in
/-- The canonical separated weak support of the true old cut
cannot contain an original lifted causal bridge from its open
past-horizon band to its open future-horizon band. No end-band
label is replaced by another with the same ambient point. -/
theorem ClassificationInput.actualS1_canonical_weak_support_excludes_a_true_original_bridge_between_open_bands
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (Aa : a∈H.cutInExterior)
    (S0 : ActualS1RetainedOriginalSides H a) :
    let G := actualS1OriginalLabelledWeakSupport H a S0
    let Γ : Set M := OriginalExteriorSideGerm.point '' G
    ∀ {b : ℝ→M} {l : ℝ},ActualS1SameOriginalRoughCausalArc H Γ b l→
      ∀ lifted : ℝ→ActualS1OriginalLabel H,
        (∀ s∈Ioo (0:ℝ) l,ContinuousAt lifted s) →
        (∀ s,(lifted s).point=b s) →
        MapsTo lifted (Icc (0:ℝ) l) G →
        ∀ s d, s∈Ioo (0:ℝ) l→d∈Ioo (0:ℝ) l→s<d→
          b s∈chronoPast H.g H.timeDirection H.saturatedEnd→
          b d∈chronoFuture H.g H.timeDirection H.saturatedEnd→False := by
  intro G Γ b l A lifted c R inG s d S D sd start finish
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have O := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (O.mem_nhds X) (fun q Q=>⟨z,Z,Q⟩)
  have ins : Γ∩H.outside⊆range H.cut.inclusion := by
    rintro x ⟨⟨q,Q,rfl⟩,X⟩
    let y : H.outside := ⟨q.point,X⟩
    have M : y∈H.cutComponent a :=
      H.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior a Aa S0 q Q X
    have N : y∈H.cutInExterior := connectedComponentIn_subset _ _ M
    exact N
  have sharp (x : M) (X : x∈Γ) (XP : x∈P) (XF : x∈F) : ActualS1StrictConormalGerm H Γ x := by
    obtain ⟨q,Q,rfl⟩ := X
    let e : H.outside := ⟨q.point,⟨XP,XF⟩⟩
    let x : H.cutComponent a := ⟨e,
      H.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior a Aa S0 q Q e.property⟩
    exact H.actualS1_old_cut_gives_strict_conormal_to_its_actual_interior_graph a Γ ins x
  have notD (u : ℝ) (U : u∈Ioo (0:ℝ) l) : b u∉H.outside := by
    intro X
    exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A U
      (sharp _ (A.2.2.1 (Ioo_subset_Icc_self U)) X.1 X.2)
      ((isOpen_Ioo.eventually_mem U).mono (fun _ Y=>A.2.2.1 (Ioo_subset_Icc_self Y)))
  obtain ⟨t,T,tP,tF,left,right⟩ := H.actualS1_same_lifted_rough_arc_has_one_physical_turn_in_original_chronology
    A lifted c R s d S D sd sharp start finish
  have tI : t∈Ioo (0:ℝ) l := ⟨S.1.trans T.1,T.2.trans D.2⟩
  have cl (u : ℝ) : b u∈closure H.outside := by
    rw [←R u]
    exact original_actual_side_germ_base_point_in_exterior_closure H.outside (lifted u)
  have J := (H.actualS1_original_chronology_exact_strata_on_exterior_closure (cl t)).2.2.2.mpr ⟨tP,tF⟩
  have after : ∀ᶠ u in 𝓝[>] t,b u∈H.HplusClosed ∧ b u∉H.HminusClosed ∧ b u∈F ∧
      ActualS1LabelIntrinsicRimContact H a S0.past (lifted u) := by
    have Y : ∀ᶠ u in 𝓝[>] t,u∈Ioo s d :=
      (isOpen_Ioo.eventually_mem T).filter_mono nhdsWithin_le_nhds
    filter_upwards [Y,(self_mem_nhdsWithin : Ioi t∈𝓝[>] t)] with u U W
    have f : b u∈F := right ⟨W,U.2.le⟩
    have oi : u∈Ioo (0:ℝ) l := ⟨S.1.trans U.1,U.2.trans D.2⟩
    have p : b u∉P := fun B=>notD u oi ⟨B,f⟩
    have pf : b u∈H.Hplus := (H.actualS1_original_chronology_exact_strata_on_exterior_closure (cl u)).2.2.1.mpr
      ⟨p,f⟩
    have hn : b u∉H.HminusClosed := fun K=>((show b u∈closure F\interior F from K).2)
      (fo.interior_eq.symm ▸ f)
    have K := (H.actualS1_canonical_labelled_support_pays_both_intrinsic_ordinary_rim_contacts
      a S0 (lifted u) (inG (Ioo_subset_Icc_self oi))).1 (fun W=>hn (R u ▸ W))
    exact ⟨pf.1,hn,f,K⟩
  have before : ∀ᶠ u in 𝓝[<] t,b u∈H.HminusClosed ∧ b u∉H.HplusClosed ∧ b u∈P ∧
      ActualS1LabelIntrinsicRimContact H a S0.future (lifted u) := by
    have Y : ∀ᶠ u in 𝓝[<] t,u∈Ioo s d :=
      (isOpen_Ioo.eventually_mem T).filter_mono nhdsWithin_le_nhds
    filter_upwards [Y,(self_mem_nhdsWithin : Iio t∈𝓝[<] t)] with u U W
    have p : b u∈P := left ⟨U.1.le,W⟩
    have oi : u∈Ioo (0:ℝ) l := ⟨S.1.trans U.1,U.2.trans D.2⟩
    have f : b u∉F := fun B=>notD u oi ⟨p,B⟩
    have pf : b u∈H.Hminus := (H.actualS1_original_chronology_exact_strata_on_exterior_closure (cl u)).2.1.mpr
      ⟨p,f⟩
    have hp : b u∉H.HplusClosed := fun K=>((show b u∈closure P\interior P from K).2)
      (po.interior_eq.symm ▸ p)
    have K := (H.actualS1_canonical_labelled_support_pays_both_intrinsic_ordinary_rim_contacts
      a S0 (lifted u) (inG (Ioo_subset_Icc_self oi))).2 (fun W=>hp (R u ▸ W))
    exact ⟨pf.1,hp,p,K⟩
  exact H.actualS1_intrinsic_rim_contacts_exclude_same_true_lifted_turn a S0 A tI
    lifted (c t tI) R J.1 J.2 after before

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_canonical_weak_support_excludes_a_true_original_bridge_between_open_bands
