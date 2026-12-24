import NULL_AREA_ACTUAL_BOX_CHART
import NULL_AREA_PAST_BOX_STACK_R3
import NULL_AREA_LOCAL_PAST_BOX_R2
import NULL_AREA_LOCAL_FRONTIER_PULLBACK_R2
import NULL_AREA_PAST_BOX_FRONTIER_R4

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The local graph of an actual open chronological past, in the
same physical product chart used for the sphere-ray flux. -/
theorem nullFlux_actual_past_graph_with_chart
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) {Q : Set M} (hQ : IsOpen Q)
    (hpast : ∀ {x y : M}, y ∈ Q → Chronological g V x y → x ∈ Q)
    {p : M} (hp : p ∈ frontier Q) :
    let z₀ := extChartAt STModel p p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ η : ℝ, ∃ hη : η^2 = 1,
      ∃ r > 0, ∃ d > 0, ∃ K : NNReal,
        let Y := Metric.ball (0:SpaceModel) r
        let J := fluxBoxFrame η hη
        let Φ := chronologyActualFramePoint p L z₀ ∘ J
        let X := Icc (-d) d ×ˢ Y
        MapsTo (fun b => z₀ + L.symm (J b)) X (extChartAt STModel p).target ∧
        (∀ b ∈ X, chronologyActualFrameMetric g p L z₀ (J b) (J (1,0)) (J (1,0)) < 0 ∧
          chronologyActualFrameMetric g p L z₀ (J b) (J (1,0))
            (chronologyActualFrameDirection V p L z₀ (J b)) < 0) ∧
        InjOn Φ X ∧
        ∃ b : Y → ℝ, LipschitzWith K b ∧ (∀ x, b x ∈ Icc (-d) d) ∧
          (∀ (x : Y) t, t ∈ Ioo (-d) d → (Φ (t,x.val) ∈ Q ↔ t < b x)) ∧
          (∀ (x : Y) t, t ∈ Ioo (-d) d → (Φ (t,x.val) ∈ frontier Q ↔ t = b x)) := by
  let z₀ := extChartAt STModel p p
  obtain ⟨L,η,hη,δ,hδ,hMap,hVert,hcenter,hcont,hInj,hopen,hcone⟩ := nullFlux_actual_box_with_chart g hg hL V hVc hV p
  let Φ := chronologyActualFramePoint p L z₀ ∘ fluxBoxFrame η hη
  let X := Metric.ball (0 : ℝ × SpaceModel) δ
  let W := X ∩ Φ ⁻¹' Q
  have hW : IsOpen W := hcont.isOpen_inter_preimage isOpen_ball hQ
  have h0 : (0:ℝ × SpaceModel) ∈ X := Metric.mem_ball_self hδ
  have hW0 : (0:ℝ × SpaceModel) ∈ frontier W := by
    apply (localOpen_frontier_pullback isOpen_ball hQ hcont hopen h0).2
    rwa [hcenter]
  let d := δ/2
  let K : NNReal := ⟨δ⁻¹,inv_nonneg.mpr hδ.le⟩
  have hd : 0 < d := half_pos hδ
  have hsmall {t : ℝ} {x : SpaceModel} (ht : t ∈ Icc (-d) d)
      (hx : x ∈ Metric.ball (0:SpaceModel) d) : (t,x) ∈ X := by
    have hx' : ‖x‖ < d := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    change dist (t,x) 0 < δ
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    exact ⟨(abs_le.mpr ht).trans_lt (half_lt_self hδ),hx'.trans (half_lt_self hδ)⟩
  have hC {t u : ℝ} {x y : SpaceModel} (ht : t ∈ Icc (-d) d) (hu : u ∈ Icc (-d) d)
      (hx : x ∈ Metric.ball (0:SpaceModel) d) (hy : y ∈ Metric.ball (0:SpaceModel) d)
      (hW : (u,y) ∈ W) (hgap : t + (K:ℝ)*dist x y < u) : (t,x) ∈ W := by
    have hv : t < u := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg K.property dist_nonneg)) hgap
    have hg' : ‖y-x‖ < δ*(u-t) := by
      have hlt : (K:ℝ)*dist x y < u-t := by linarith only [hgap]
      change δ⁻¹ * dist x y < u-t at hlt
      rw [← div_eq_inv_mul] at hlt
      rw [← dist_eq_norm,dist_comm,mul_comm]
      exact (div_lt_iff₀ hδ).mp hlt
    have hxy := hcone (t,x) (hsmall ht hx) (u,y) (hsmall hu hy) hv hg'
    exact ⟨hsmall ht hx,hpast hW.2 (Relation.TransGen.single hxy)⟩
  obtain ⟨r,hr,hrd,hStack⟩ := localPastBox_boundary_stack hW hW0 (neg_lt_zero.mpr hd)
    hd K.property hd hC
  let Y := Metric.ball (0:SpaceModel) r
  let j : ℝ × Y → ℝ × SpaceModel := fun q => (q.1,q.2.val)
  let W' := j ⁻¹' W
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hWo : IsOpen W' := hW.preimage hj
  have hb (x : Y) : ((-d), x) ∈ W' := (hStack x.val x.property).1
  have hbox {t u : ℝ} {x y : Y} (ht : t ∈ Icc (-d) d) (hu : u ∈ Icc (-d) d)
    (hy : (u,y) ∈ W') (hg : t + (K:ℝ)*dist x y < u) : (t,x) ∈ W' :=
    hC ht hu (x.property.trans_le hrd) (y.property.trans_le hrd) hy hg
  let b := localPastBoxHeight W' (-d) d
  have hLip : LipschitzWith K b := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact localPastBox_height_lipschitz (neg_le_self hd.le) K.property hb hbox x y
  have hread (t : ℝ) (ht : t ∈ Ioo (-d) d) (x : Y) : (t,x) ∈ W' ↔ t < b x :=
    localPastBox_below_graph hWo hbox ht x (hb x)
  have hid : IsOpenMap (@id ℝ) := by
    intro U hU
    simpa only [image_id] using hU
  have hjopen : IsOpenMap j :=
    hid.prodMap ((show IsOpen Y from isOpen_ball).isOpenEmbedding_subtypeVal.isOpenMap)
  have hX : Icc (-d) d ×ˢ Y ⊆ X := fun c hc => hsmall hc.1 (hc.2.trans_le hrd)
  have hBound (x : Y) : b x ∈ Icc (-d) d := by
    have hlow : (-d) ∈ {t | t ∈ Icc (-d) d ∧ (t,x) ∈ W'} :=
      ⟨⟨le_rfl,neg_le_self hd.le⟩,hb x⟩
    have hupper : BddAbove {t | t ∈ Icc (-d) d ∧ (t,x) ∈ W'} := ⟨d,fun _ h => h.1.2⟩
    exact ⟨le_csSup hupper hlow,csSup_le ⟨_,hlow⟩ (fun _ h => h.1.2)⟩
  refine ⟨L,η,hη,r,hr,d,hd,K,hMap.mono_left hX,fun c hc => hVert c (hX hc),
    hInj.mono hX,b,hLip,hBound,?_,?_⟩
  · intro x t ht
    have hx := hsmall (Ioo_subset_Icc_self ht) (x.property.trans_le hrd)
    exact (⟨fun h => ⟨hx,h⟩, fun h => h.2⟩ : Φ (t,x.val) ∈ Q ↔ (t,x) ∈ W').trans (hread t ht x)
  · intro x t ht
    have hx := hsmall (Ioo_subset_Icc_self ht) (x.property.trans_le hrd)
    have h1 : (t,x.val) ∈ frontier W ↔ Φ (t,x.val) ∈ frontier Q :=
      localOpen_frontier_pullback isOpen_ball hQ hcont hopen hx
    have h2 : (t,x) ∈ frontier W' ↔ (t,x.val) ∈ frontier W := by
      simpa only [univ_inter] using localOpen_frontier_pullback (B:=univ) (f:=j) isOpen_univ hW
        hj.continuousOn (fun U _ hU => hjopen U hU) (x:=(t,x)) (mem_univ _)
    exact (h2.trans h1).symm.trans (localPastBox_frontier_of_graph hWo hLip.continuous hread ht x)

end
end EMClassification

#print axioms EMClassification.nullFlux_actual_past_graph_with_chart
