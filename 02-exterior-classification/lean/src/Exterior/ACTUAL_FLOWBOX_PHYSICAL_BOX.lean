import DOC_ACTUAL_FLOWBOX_LOCAL_INVERSE

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxPhysicalBox
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    let e := extChartAt STModel x.val
    let L := (actualFlowboxCoordinate i).ker
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (-δ) δ, ∀ v : L, v ∈ Metric.ball 0 δ →
      (t,v) ∈ (H.actualFlowboxLocal x i hi).source ∧
      e x.val + (v : SpaceTimeModel) ∈ e.target ∧
      e.symm (e x.val + (v : SpaceTimeModel)) ∈ e.source ∧
      e.symm (e x.val + (v : SpaceTimeModel)) ∈ H.outside ∧
      H.flow.eval t (e.symm (e x.val + (v : SpaceTimeModel))) ∈ e.source := by
  let e := extChartAt STModel x.val
  let L := (actualFlowboxCoordinate i).ker
  let z : SpaceTimeModel := e x.val
  let A : L → SpaceTimeModel := fun v => z + (v : SpaceTimeModel)
  let B : Set L := A ⁻¹' e.target
  let C : L → M := fun v => e.symm (A v)
  let V : Set L := B ∩ C ⁻¹' (e.source ∩ H.outside)
  have hs : x.val ∈ e.source := mem_extChartAt_source x.val
  have ht : z ∈ e.target := e.map_source hs
  have hA : Continuous A := continuous_const.add continuous_subtype_val
  have hB : IsOpen B := (isOpen_extChartAt_target x.val).preimage hA
  have hC : ContinuousOn C B :=
    (continuousOn_extChartAt_symm x.val).comp hA.continuousOn (fun _ hb => hb)
  have hV : IsOpen V := hC.isOpen_inter_preimage hB
    ((isOpen_extChartAt_source x.val).inter H.actualOutside_isOpen)
  have ha0 : A 0 = z := by simp [A]
  have hc0 : C 0 = x.val := by
    change e.symm (A 0) = x.val
    rw [ha0]
    exact e.left_inv hs
  have hv0 : (0 : L) ∈ V := by
    change A 0 ∈ e.target ∧ C 0 ∈ e.source ∩ H.outside
    rw [ha0,hc0]
    exact ⟨ht,hs,x.property⟩
  let P : Set (ℝ × L) := univ ×ˢ V
  let Ψ : ℝ × L → M := fun a => H.flow.eval a.1 (C a.2)
  have hP : IsOpen P := isOpen_univ.prod hV
  have hΨ : ContinuousOn Ψ P := by
    have hCV : ContinuousOn C V := hC.mono (fun _ hv => hv.1)
    exact H.flow_smooth.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk (hCV.comp continuous_snd.continuousOn (fun _ ha => ha.2)))
  let W : Set (ℝ × L) := (H.actualFlowboxLocal x i hi).source ∩ (P ∩ Ψ ⁻¹' e.source)
  have hW : IsOpen W := (H.actualFlowboxLocal x i hi).open_source.inter
    (hΨ.isOpen_inter_preimage hP (isOpen_extChartAt_source x.val))
  have hw0 : (0 : ℝ × L) ∈ W := by
    refine ⟨H.actualFlowboxLocal_zero_mem_source x i hi, ⟨⟨mem_univ _,hv0⟩,?_⟩⟩
    change H.flow.eval 0 (C 0) ∈ e.source
    rw [H.flow.zero,hc0]
    exact hs
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hW 0 hw0
  refine ⟨δ,hδ,?_⟩
  intro t ht' v hv
  have htv : (t,v) ∈ Metric.ball (0 : ℝ × L) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ht', by simpa only [Metric.mem_ball,dist_zero_right] using hv⟩
  have hmem := hball htv
  have hphys : v ∈ V := hmem.2.1.2
  exact ⟨hmem.1,hphys.1,hphys.2.1,hphys.2.2,hmem.2.2⟩
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxPhysicalBox
