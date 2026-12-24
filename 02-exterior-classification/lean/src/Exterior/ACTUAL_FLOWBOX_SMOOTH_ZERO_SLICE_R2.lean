import DOC_ACTUAL_FLOWBOX_ZERO_SLICE_R3
import DOC_ACTUAL_FLOWBOX_SMOOTH_INVERSE
import DOC_ACTUAL_FLOWBOX_PHYSICAL_BOX_WITHIN

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxZeroSlice_smoothBox_injOn
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    let e := extChartAt STModel x.val
    let L := (actualFlowboxCoordinate i).ker
    let f := H.actualFlowboxLocal x i hi
    ∃ W : Set (ℝ × L), IsOpen (f '' W) ∧ e x.val ∈ f '' W ∧
      f '' W ⊆ f.target ∧ ContDiffOn ℝ ∞ f.symm (f '' W) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set L,
      IsOpen V ∧ 0 ∈ V ∧ V ⊆ Metric.ball 0 δ ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ v ∈ V,
        (t,v) ∈ (H.actualFlowboxLocal x i hi).source ∧
        e x.val + (v : SpaceTimeModel) ∈ e.target ∧
        e.symm (e x.val + (v : SpaceTimeModel)) ∈ e.source ∧
        e.symm (e x.val + (v : SpaceTimeModel)) ∈ H.outside ∧
        H.flow.eval t (e.symm (e x.val + (v : SpaceTimeModel))) ∈ e.source ∧
         (t,v) ∈ W) ∧
      (∀ v ∈ V, (H.actualFlowboxZeroSlice x i v).val =
        e.symm (e x.val + (v : SpaceTimeModel))) ∧
      InjOn (fun v => Quotient.mk (orbitSetoid H.flow H.outside)
        (H.actualFlowboxZeroSlice x i v)) V := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := SpaceTimeModel) (M := M)
  let _ : LocallyCompactSpace H.outside := H.actualOutside_isOpen.locallyCompactSpace
  obtain ⟨K,hK,hKn⟩ := exists_compact_mem_nhds x
  have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hKn
  let L := (actualFlowboxCoordinate i).ker
  let e := extChartAt STModel x.val
  let A : L → SpaceTimeModel := fun v => e x.val + (v : SpaceTimeModel)
  let C : L → M := fun v => e.symm (A v)
  obtain ⟨W,hW,h00,_,_,_,hImg,hctr,hT,hInv⟩ := H.actualFlowboxLocal_smoothDomains x i hi
  obtain ⟨δ,hδ,hbox⟩ := H.actualFlowboxPhysicalBox_within x i hi W hW h00
  have ht0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  obtain ⟨U,hU,hxU,_,hret⟩ := H.actualStationaryAction_noReturn_near x hK hxK hδ
  obtain ⟨O,hO,hOU⟩ := isOpen_induced_iff.mp hU
  have hOU' : (Subtype.val ⁻¹' O : Set H.outside) = U := by
    exact hOU
  have hA : Continuous A := continuous_const.add continuous_subtype_val
  have hC : ContinuousOn C (Metric.ball 0 δ) :=
    (continuousOn_extChartAt_symm x.val).comp hA.continuousOn
      (fun v hv => (hbox 0 ht0 v hv).2.1)
  let V : Set L := Metric.ball 0 δ ∩ C ⁻¹' O
  have hV : IsOpen V := hC.isOpen_inter_preimage Metric.isOpen_ball hO
  have hc0 : C 0 = x.val := by
    change e.symm (A 0) = x.val
    have hz : A 0 = e x.val := by simp [A]
    rw [hz]
    exact e.left_inv (mem_extChartAt_source x.val)
  have hV0 : (0 : L) ∈ V := by
    refine ⟨Metric.mem_ball_self hδ,?_⟩
    change C 0 ∈ O
    rw [hc0]
    have hm : x ∈ (Subtype.val ⁻¹' O : Set H.outside) := by rw [hOU']; exact hxU
    exact hm
  have hread (v : L) (hv : v ∈ V) : (H.actualFlowboxZeroSlice x i v).val = C v := by
    have ho : C v ∈ H.outside := (hbox 0 ht0 v hv.1).2.2.2.1
    simp only [ClassificationInput.actualFlowboxZeroSlice, dite_eq_left ho, C, A, e]
  have hsliceU (v : L) (hv : v ∈ V) : H.actualFlowboxZeroSlice x i v ∈ U := by
    rw [← hOU']
    change (H.actualFlowboxZeroSlice x i v).val ∈ O
    rw [hread v hv]
    exact hv.2
  refine ⟨W,hImg,hctr,hT,hInv,δ,hδ,V,hV,hV0,fun _ hv => hv.1,
    fun t ht v hv => hbox t ht v hv.1,hread,?_⟩
  intro v hv w hw heq
  obtain ⟨t,ht⟩ := Quotient.exact heq
  have htd : |t| < δ := hret _ _ (hsliceU v hv) (hsliceU w hw) t ht
  have htI : t ∈ Ioo (-δ) δ := abs_lt.mp htd
  rw [hread v hv,hread w hw] at ht
  have hF : H.actualFlowboxMap x i (t,v) = H.actualFlowboxMap x i (0,w) := by
    change e (H.flow.eval t (C v)) = e (H.flow.eval 0 (C w))
    rw [H.flow.zero,ht]
  have hpair := (H.actualFlowboxLocal x i hi).injOn
    (hbox t htI v hv.1).1 (hbox 0 ht0 w hw.1).1 (by
      simpa only [H.actualFlowboxLocal_apply] using hF)
  exact congrArg Prod.snd hpair
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxZeroSlice_smoothBox_injOn
