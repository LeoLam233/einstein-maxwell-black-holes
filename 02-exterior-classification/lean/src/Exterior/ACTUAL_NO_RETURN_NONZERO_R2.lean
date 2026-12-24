import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import STATIONARY_GENERATOR_PUSHFORWARD
import Mathlib.Analysis.Calculus.MeanValue

/- Original checked-digest draft block: DOC_ACTUAL_FREE_GENERATOR_NONZERO -/
open Set
open scoped Manifold NNReal

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A zero of the actual stationary generator would give a local constant
actual orbit, contrary to freeness. This does not identify nonzero with
timelike; the orbit may pass through an ergoregion. -/
theorem ClassificationInput.actualStationaryGenerator_nonzero
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) : H.T p.val ≠ 0 := by
  intro hzero
  let x := p.val
  let c := fun t : ℝ => H.flow.eval t x
  let e := extChartAt STModel x
  let U := c ⁻¹' e.source
  obtain ⟨hc,hgen⟩ := H.complete_generator x
  have hU : IsOpen U := (isOpen_extChartAt_source x).preimage hc.continuous
  have hx : c 0=x := H.flow.zero x
  have h0 : 0 ∈ U := by
    change c 0 ∈ e.source
    rw [hx]
    exact mem_extChartAt_source x
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let b := δ/2
  have hb : 0 < b := by dsimp [b]; linarith
  let I := Icc (0:ℝ) b
  have hIU (t : ℝ) (ht : t ∈ I) : t ∈ U := by
    apply hδU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [b]; linarith)
  have hz (t : ℝ) : H.T (c t) = 0 := by
    have hdt : MDifferentiableAt STModel STModel (H.flow.eval t) x :=
      (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
    rw [← stationaryGenerator_pushforward H.flow H.T H.complete_generator t x hdt]
    change mfderiv STModel STModel (H.flow.eval t) x (H.T x) = 0
    rw [hzero,map_zero]
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivAt (e ∘ c) 0 t := by
    have hd : MDifferentiableAt RModel STModel c t := hc.contMDiffAt.mdifferentiableAt (by simp)
    have hm := (chronologyActualForwardChartJet c x t hd (hIU t ht)).1
    have hv : velocity c t = 0 :=
      (show velocity c t = H.T (c t) from hgen t).trans (hz t)
    rw [hv,map_zero] at hm
    exact hm
  have hLip : LipschitzOnWith (0:ℝ≥0) (e ∘ c) I := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun t ht => (hD t ht).differentiableAt) ?_
      (convex_Icc 0 b)
    intro t ht
    simp only [(hD t ht).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_zero, nnnorm_zero, le_refl]
  have haI : 0 ∈ I := left_mem_Icc.mpr hb.le
  have hbI : b ∈ I := right_mem_Icc.mpr hb.le
  have hdist := hLip.dist_le_mul b hbI 0 haI
  simp only [NNReal.coe_zero,zero_mul] at hdist
  have heq := dist_le_zero.mp hdist
  have hr : c b=x := (e.injOn (hIU b hbI) (hIU 0 haI) heq).trans hx
  exact (ne_of_gt hb) (H.actualStationaryAction_free p b hr)

end EMClassification

/- Original checked-digest draft block: DOC_ACTUAL_QUOTIENT_NO_RETURN -/
open Set

namespace EMClassification

/-- Localization of the actual flow graph, once its compact inverse images and
the trivial stabilizer at the chart centre have been established. -/
theorem actualStationaryAction_noReturn_near {M : Type*} [TopologicalSpace M]
    [T2Space M] (φ : StationaryFlow M) (hφ : Continuous (fun a : ℝ × M => φ.eval a.1 a.2))
    (hcompact : ∀ C : Set (M × M), IsCompact C →
      IsCompact ((fun a : ℝ × M => (a.2,φ.eval a.1 a.2)) ⁻¹' C))
    (p : M) {K : Set M} (hK : IsCompact K) (hp : p ∈ interior K)
    (hfree : ∀ t, φ.eval t p = p → t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ K ∧
      ∀ (x y : M), x ∈ U → y ∈ U → ∀ t, φ.eval t x = y → |t| < ε := by
  let A : ℝ × M → M × M := fun a => (a.2,φ.eval a.1 a.2)
  let L : Set (ℝ × M) := {a | ε ≤ |a.1|}
  have hA : Continuous A := continuous_snd.prodMk hφ
  have hL : IsClosed L := isClosed_le continuous_const (continuous_abs.comp continuous_fst)
  let C := A '' (A ⁻¹' (K ×ˢ K) ∩ L)
  have hC : IsClosed C :=
    (((hcompact _ (hK.prod hK)).inter_right hL).image hA).isClosed
  have hn : (p,p) ∉ C := by
    rintro ⟨⟨t,x⟩,⟨_,ht⟩,he⟩
    have hx : x = p := congrArg Prod.fst he
    subst x
    have htp : φ.eval t p = p := congrArg Prod.snd he
    have htime : ε ≤ |t| := ht
    rw [hfree t htp, abs_zero] at htime
    exact (not_le_of_gt hε) htime
  have hoff : Cᶜ ∈ nhds ((p,p) : M × M) := hC.isOpen_compl.mem_nhds hn
  rw [nhds_prod_eq] at hoff
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hoff
  obtain ⟨U₀,hU₀U,hU₀,hpU⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀,hV₀V,hV₀,hpV⟩ := mem_nhds_iff.mp hV
  refine ⟨(U₀ ∩ V₀) ∩ interior K, (hU₀.inter hV₀).inter isOpen_interior,
    ⟨⟨hpU,hpV⟩,hp⟩, fun _ hx => interior_subset hx.2, ?_⟩
  intro x y hx hy t htime
  by_contra! ht
  have hxy : (x,y) ∉ C := hUV ⟨hU₀U hx.1.1,hV₀V hy.1.2⟩
  apply hxy
  refine ⟨(t,x),⟨?_,ht⟩,?_⟩
  · change (x,φ.eval t x) ∈ K ×ˢ K
    rw [htime]
    exact ⟨interior_subset hx.2,interior_subset hy.2⟩
  · change (x,φ.eval t x) = (x,y)
    rw [htime]

end EMClassification

/- Original checked-digest draft block: DOC_ACTUAL_QUOTIENT_NO_RETURN_FROM_H -/
open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The no-return theorem in the original exterior with its original action.
The compact chart neighborhood `K` is only a local choice for the quotient
chart, not an additional assumption on `ClassificationInput`. -/
theorem ClassificationInput.actualStationaryAction_noReturn_near
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside)
    {K : Set H.outside} (hK : IsCompact K) (hp : p ∈ interior K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set H.outside, IsOpen U ∧ p ∈ U ∧ U ⊆ K ∧
      ∀ x y : H.outside, x ∈ U → y ∈ U → ∀ t,
        H.flow.eval t x.val = y.val → |t| < ε := by
  let _ : T2Space M := H.hausdorff
  let φ : StationaryFlow H.outside :=
    { eval := stationaryRestriction H.flow H.outside H.outside_stationary
      zero := fun x => Subtype.ext (H.flow.zero x.val)
      add := fun a b x => Subtype.ext (H.flow.add a b x.val) }
  have hφ : Continuous (fun a : ℝ × H.outside => φ.eval a.1 a.2) :=
    continuous_snd.comp H.actualOrbitActionMap_continuous
  have hcompact (C : Set (H.outside × H.outside)) (hC : IsCompact C) :
      IsCompact ((fun a : ℝ × H.outside => (a.2,φ.eval a.1 a.2)) ⁻¹' C) :=
    H.actualOrbitCompactPreimages C hC
  have hfree (t : ℝ) (h : φ.eval t p = p) : t = 0 :=
    H.actualStationaryAction_free p t (congrArg Subtype.val h)
  obtain ⟨U,hU,hpU,hUK,hret⟩ :=
    EMClassification.actualStationaryAction_noReturn_near φ hφ hcompact p hK hp hfree hε
  exact ⟨U,hU,hpU,hUK,fun x y hx hy t ht => hret x y hx hy t (Subtype.ext ht)⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualStationaryGenerator_nonzero
#print axioms EMClassification.actualStationaryAction_noReturn_near
#print axioms EMClassification.ClassificationInput.actualStationaryAction_noReturn_near
