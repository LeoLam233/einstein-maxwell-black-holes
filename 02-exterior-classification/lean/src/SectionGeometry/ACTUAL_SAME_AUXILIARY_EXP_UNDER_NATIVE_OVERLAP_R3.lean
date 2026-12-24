import TOD4_S1_ACTUAL_AUXILIARY_GEODESIC_PHASE_RECHART_AND_SPRAY_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_CHART_INDEPENDENT

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open GeodesicPath ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {O : Set M}
variable {c d : ℝ→M×SpaceTimeModel} {a b t : ℝ} {p : M}

theorem actualS1_auxiliary_native_geo_read
    (D : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O c s)
    (P : ∀ s∈Icc a b,(c s).1∈(extChartAt STModel p).source) :
    let e := extChartAt STModel p
    TrueGeodesicArc (H.actualS1AuxiliaryWrittenMetric V p) (e.target∩e.symm ⁻¹' O)
      (phaseIn p∘c) (Icc a b) := by
  intro e s S
  have hp := P s S
  refine ⟨⟨e.map_source hp,?_⟩,(D s S).read p hp⟩
  change e.symm (e (c s).1)∈O
  rw [e.left_inv hp]
  exact (D s S).within

theorem actualS1_auxiliary_geo_local_iff
    (R : ∀ q : M,let e := extChartAt STModel q
      RegularSpray (H.actualS1AuxiliaryWrittenMetric V q) (e.target∩e.symm ⁻¹' O))
    (AB : a≤b) (C : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O c s)
    (D : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O d s)
    (P : ∀ s∈Icc a b,(c s).1∈(extChartAt STModel p).source ∧ (d s).1∈(extChartAt STModel p).source) :
    c a=d a↔c b=d b := by
  have C' := actualS1_auxiliary_native_geo_read (p:=p) C (fun s hs=>(P s hs).1)
  have D' := actualS1_auxiliary_native_geo_read (p:=p) D (fun s hs=>(P s hs).2)
  have K (s : ℝ) (S : s∈Icc a b) (E : (phaseIn p∘c) s=(phaseIn p∘d) s) : c s=d s :=
    (phaseOut_in p (z:=c s) (P s S).1).symm.trans
      ((congrArg (phaseOut p) E).trans (phaseOut_in p (z:=d s) (P s S).2))
  exact ⟨fun E=>K b (right_mem_Icc.mpr AB)
    (trueGeodesicArc_unique (R p) C' D' (congrArg (phaseIn p) E) (right_mem_Icc.mpr AB)),
    fun E=>K a (left_mem_Icc.mpr AB)
    (trueGeodesicArc_unique_back (R p) C' D' (congrArg (phaseIn p) E) (left_mem_Icc.mpr AB))⟩

theorem actualS1_auxiliary_original_geo_uniq_near
    (R : ∀ q : M,let e := extChartAt STModel q
      RegularSpray (H.actualS1AuxiliaryWrittenMetric V q) (e.target∩e.symm ⁻¹' O))
    (hc : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O c s)
    (hd : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O d s) (ht : t∈Icc a b) :
    ∀ᶠ s in 𝓝[Icc a b] t,c t=d t↔c s=d s := by
  let _ : T2Space M := H.hausdorff
  have h₁ := (hc t ht).cont
  have h₂ := (hd t ht).cont
  by_cases he : (c t).1=(d t).1
  · let p := (c t).1
    let A := (extChartAt STModel p).source
    have ho : IsOpen A := isOpen_extChartAt_source p
    have hp : (c t).1∈A := mem_extChartAt_source p
    have hq : (d t).1∈A := he ▸ hp
    have hx : ∀ᶠ r in 𝓝 t,(c r).1∈A ∧ (d r).1∈A :=
      (h₁.eventually (ho.eventually_mem hp)).and (h₂.eventually (ho.eventually_mem hq))
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hx
    rw [Real.ball_eq_Ioo] at hsub
    have ht' : t∈Ioo (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
    have loc {u v : ℝ} (hu : u∈Icc a b) (hv : v∈Icc a b)
        (hu' : u∈Ioo (t-ε) (t+ε)) (hv' : v∈Ioo (t-ε) (t+ε)) (huv : u≤v) : c u=d u↔c v=d v :=
      actualS1_auxiliary_geo_local_iff (p:=p) R huv
        (fun r hr=>hc r ⟨hu.1.trans hr.1,hr.2.trans hv.2⟩)
        (fun r hr=>hd r ⟨hu.1.trans hr.1,hr.2.trans hv.2⟩)
        (fun _ hr=>hsub ⟨hu'.1.trans_le hr.1,hr.2.trans_lt hv'.2⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht')] with s hs hs'
    rcases le_total t s with h|h
    · exact loc ht hs ht' hs' h
    · exact (loc hs ht hs' ht' h).symm
  obtain ⟨U,W,hU,hW,hu,hw,dis⟩ := t2_separation he
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h₁.eventually (hU.eventually_mem hu),h₂.eventually (hW.eventually_mem hw)] with s hs hq
  have hn : c s≠d s := fun hx=>Set.disjoint_left.mp dis hs (by change (c s).1∈W; rw [hx]; exact hq)
  exact iff_of_false (fun eq=>he (congrArg Prod.fst eq)) hn

theorem actualS1_auxiliary_original_geo_unique
    (R : ∀ q : M,let e := extChartAt STModel q
      RegularSpray (H.actualS1AuxiliaryWrittenMetric V q) (e.target∩e.symm ⁻¹' O))
    (hc : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O c s)
    (hd : ∀ s∈Icc a b,ActualS1AuxiliaryGeoAt H V O d s) (ht : t∈Icc a b) (E : c t=d t) :
    EqOn c d (Icc a b) := by
  intro s S
  have T := isPreconnected_Icc.induction₂ (fun u v=>c u=d u↔c v=d v)
    (fun _ hu=>actualS1_auxiliary_original_geo_uniq_near R hc hd hu)
    (fun _ _ _ _ _ _ h₁ h₂=>h₁.trans h₂) (fun _ _ _ _ h=>h.symm) ht S
  exact T.mp E

end ClassificationInput

set_option maxHeartbeats 1300000 in
/-- The positive auxiliary exponential is an actual single physical
map on all native overlaps in the specified open tube. -/
theorem ClassificationInput.actualS1_auxiliary_written_exp_is_same_original_map_on_overlaps
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (p q : M) {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) Op zp)
    (B : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V q) Oq zq)
    (AP : Op⊆(extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' O)
    (BQ : Oq⊆(extChartAt STModel q).target∩(extChartAt STModel q).symm ⁻¹' O)
    {u v : GeodesicState} (U : u∈A.domain) (W : v∈B.domain) (E : phaseOut p u=phaseOut q v) :
    (extChartAt STModel p).symm (A.exp u)=(extChartAt STModel q).symm (B.exp v) := by
  let c := phaseOut p∘A.unitArc u
  let d := phaseOut q∘B.unitArc v
  have au (s : ℝ) (S : s∈Icc (0:ℝ) 1) : ActualS1AuxiliaryGeoAt H V O c s := by
    have J := A.unitArc_true U s ⟨(by norm_num : (-1:ℝ)≤0).trans S.1,S.2⟩
    exact H.actualS1_auxiliary_native_written_geodesic_produces_same_physical_jet V O Oo KT VS _
      s p (AP J.1).1 (AP J.1).2 J.2
  have av (s : ℝ) (S : s∈Icc (0:ℝ) 1) : ActualS1AuxiliaryGeoAt H V O d s := by
    have J := B.unitArc_true W s ⟨(by norm_num : (-1:ℝ)≤0).trans S.1,S.2⟩
    exact H.actualS1_auxiliary_native_written_geodesic_produces_same_physical_jet V O Oo KT VS _
      s q (BQ J.1).1 (BQ J.1).2 J.2
  have start : c 0=d 0 := by dsimp only [c,d,comp_apply]; rw [A.unitArc_zero,B.unitArc_zero]; exact E
  have endeq := actualS1_auxiliary_original_geo_unique
    (H.actualS1_positive_auxiliary_written_spray_is_regular V O Oo KT VS)
    au av (left_mem_Icc.mpr zero_le_one) start (right_mem_Icc.mpr zero_le_one)
  have same := congrArg Prod.fst endeq
  change (extChartAt STModel p).symm (A.unitArc u 1).1=(extChartAt STModel q).symm (B.unitArc v 1).1 at same
  rwa [A.unitArc_one U,B.unitArc_one W] at same

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_original_geo_unique
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_written_exp_is_same_original_map_on_overlaps
