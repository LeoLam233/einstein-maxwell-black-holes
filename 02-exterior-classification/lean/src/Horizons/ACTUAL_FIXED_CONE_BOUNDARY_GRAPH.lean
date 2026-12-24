import NULL_AREA_ACTUAL_GRAPH_CHART
import NULL_AREA_GRAPH_EXTENSION_BOUNDED
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The Lipschitz boundary graph in a previously chosen physical cone box. -/
theorem horizon_fixed_cone_boundary_graph
    {M : Type*} [TopologicalSpace M] {Q : Set M}
    (Φ : ℝ × SpaceModel → M) (R : M → M → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hQ : IsOpen Q) (h0Q : Φ 0 ∈ frontier Q)
    (hcont : ContinuousOn Φ (ball 0 δ))
    (hopen : ∀ U ⊆ ball 0 δ, IsOpen U → IsOpen (Φ '' U))
    (hcone : ∀ x ∈ ball 0 δ, ∀ y ∈ ball 0 δ, x.1 < y.1 →
      ‖y.2-x.2‖ < δ*(y.1-x.1) → R (Φ x) (Φ y))
    (hpast : ∀ {x y : M}, y ∈ Q → R x y → x ∈ Q) :
    ∃ r > 0, ∃ d > 0, ∃ K : NNReal,
      ∃ b : SpaceModel → ℝ, LipschitzWith K b ∧ b 0 = 0 ∧
        ∀ y ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) r,
          (Φ y ∈ Q ↔ y.1 < b y.2) ∧
          (Φ y ∈ frontier Q ↔ y.1 = b y.2) := by
  let X := Metric.ball (0 : ℝ × SpaceModel) δ
  let W := X ∩ Φ ⁻¹' Q
  have hW : IsOpen W := hcont.isOpen_inter_preimage isOpen_ball hQ
  have h0 : (0:ℝ × SpaceModel) ∈ X := Metric.mem_ball_self hδ
  have hW0 : (0:ℝ × SpaceModel) ∈ frontier W := by
    exact (localOpen_frontier_pullback isOpen_ball hQ hcont hopen h0).2 h0Q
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
    exact ⟨hsmall ht hx,hpast hW.2 hxy⟩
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
  have hBound (x : Y) : b x ∈ Icc (-d) d := by
    have hlow : (-d) ∈ {t | t ∈ Icc (-d) d ∧ (t,x) ∈ W'} :=
      ⟨⟨le_rfl,neg_le_self hd.le⟩,hb x⟩
    have hupper : BddAbove {t | t ∈ Icc (-d) d ∧ (t,x) ∈ W'} := ⟨d,fun _ h => h.1.2⟩
    exact ⟨le_csSup hupper hlow,csSup_le ⟨_,hlow⟩ (fun _ h => h.1.2)⟩
  obtain ⟨β,hβ,_,hβEq,_⟩ := nullArea_graph_extension_bounded (neg_le_self hd.le) hLip hBound
  have hall (y : ℝ × SpaceModel) (hy : y ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) r) :
      (Φ y ∈ Q ↔ y.1 < β y.2) ∧ (Φ y ∈ frontier Q ↔ y.1 = β y.2) := by
    let x : Y := ⟨y.2,hy.2⟩
    have hx := hsmall (Ioo_subset_Icc_self hy.1) (x.property.trans_le hrd)
    rw [hβEq x]
    refine ⟨(⟨fun h => ⟨hx,h⟩, fun h => h.2⟩ : Φ y ∈ Q ↔ (y.1,x) ∈ W').trans (hread y.1 hy.1 x),?_⟩
    have h1 : y ∈ frontier W ↔ Φ y ∈ frontier Q :=
      localOpen_frontier_pullback isOpen_ball hQ hcont hopen hx
    have h2 : (y.1,x) ∈ frontier W' ↔ y ∈ frontier W := by
      simpa only [univ_inter] using localOpen_frontier_pullback (B:=univ) (f:=j) isOpen_univ hW
        hj.continuousOn (fun U _ hU => hjopen U hU) (x:=(y.1,x)) (mem_univ _)
    exact (h2.trans h1).symm.trans (localPastBox_frontier_of_graph hWo hLip.continuous hread hy.1 x)
  have hcenter := (hall 0 ⟨⟨neg_lt_zero.mpr hd,hd⟩,mem_ball_self hr⟩).2.mp h0Q
  exact ⟨r,hr,d,hd,K,β,hβ,hcenter.symm,hall⟩
end
end EMClassification
#print axioms EMClassification.horizon_fixed_cone_boundary_graph