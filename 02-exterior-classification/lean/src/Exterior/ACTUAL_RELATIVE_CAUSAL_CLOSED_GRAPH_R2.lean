import CHRONOLOGY_ACTUAL_CENTERED_DATA_R3
import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set Filter
open scoped Manifold Topology ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Every point of the real exterior is approached both chronologically
from the past and from the future by actual local timelike chords.
No timelikeness of the stationary generator is used at the point. -/
theorem ClassificationInput.actualRelative_localChronology
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    p ∈ closure {q : H.outside | Chronological H.g H.timeDirection q.val p.val} ∧
    p ∈ closure {q : H.outside | Chronological H.g H.timeDirection p.val q.val} := by
  let p₀ := p.val
  let e := extChartAt STModel p₀
  let z₀ := e p₀
  obtain ⟨L,η,hη,r,hr,C,hdata⟩ := chronologyActualCenter_openingData
    H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p₀
  let E := chronologyFixedTimeVector η
  let F := chronologyActualFramePoint p₀ L z₀
  let P := Metric.closedBall (0 : SpaceTimeModel) r
  have hmap : ∀ z ∈ P, z₀+L.symm z ∈ e.target := hdata.1
  have h0 : (0 : SpaceTimeModel) ∈ P := Metric.mem_closedBall_self hr.le
  have hF0 : F 0 = p₀ := by
    change e.symm (e p₀+L.symm 0) = p₀
    rw [map_zero,add_zero]
    exact e.left_inv (mem_extChartAt_source p₀)
  have hFc : ContinuousOn F P :=
    (continuousOn_extChartAt_symm p₀).comp
      (continuous_const.add L.symm.continuous).continuousOn hmap
  have hF : ContinuousAt F 0 := (hFc 0 h0).continuousAt (Metric.closedBall_mem_nhds _ hr)
  have hE : ‖E‖ = 1 := chronologyFixedTime_norm_eq η hη
  have hpa (W : Set M) (hW : IsOpen W) (hpW : p₀ ∈ W) :
      (∃ q ∈ W, Chronological H.g H.timeDirection q p₀) ∧
      (∃ q ∈ W, Chronological H.g H.timeDirection p₀ q) := by
    have hn : F ⁻¹' W ∈ 𝓝 (0 : SpaceTimeModel) :=
      hF (hW.mem_nhds (hF0.symm ▸ hpW))
    obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp hn
    let s := min δ r / 2
    have hs : 0 < s := half_pos (lt_min hδ hr)
    have hsδ : s < δ := (half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
    have hsr : s < r := (half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
    let u := -(s • E)
    let v := s • E
    have hvn : ‖v‖ = s := by rw [show v = s • E from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hs.le,hE,mul_one]
    have hun : ‖u‖ = s := (norm_neg v).trans hvn
    have huP : u ∈ P := Metric.mem_closedBall.mpr (by simpa only [dist_zero_right,hun] using hsr.le)
    have hvP : v ∈ P := Metric.mem_closedBall.mpr (by simpa only [dist_zero_right,hvn] using hsr.le)
    have huW : F u ∈ W := hδW (Metric.mem_ball.mpr (by simpa only [dist_zero_right,hun] using hsδ))
    have hvW : F v ∈ W := hδW (Metric.mem_ball.mpr (by simpa only [dist_zero_right,hvn] using hsδ))
    have hcone (z : SpaceTimeModel) (hz : z ∈ P) :
        chronologyActualFrameMetric H.g p₀ L z₀ z v v < 0 ∧
        chronologyActualFrameMetric H.g p₀ L z₀ z v
          (chronologyActualFrameDirection H.timeDirection p₀ L z₀ z) < 0 := by
      have h := hdata.2.1 z hz
      change chronologyActualFrameMetric H.g p₀ L z₀ z (s • E) (s • E) < 0 ∧
        chronologyActualFrameMetric H.g p₀ L z₀ z (s • E)
          (chronologyActualFrameDirection H.timeDirection p₀ L z₀ z) < 0
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact ⟨mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs h.1),
        mul_neg_of_pos_of_neg hs h.2⟩
    have hpast := chronologyActualFrame_chord H.g H.timeDirection p₀ L z₀ P
      (convex_closedBall _ _) hmap u 0 huP h0
      (fun z hz => by simpa only [zero_sub,u,neg_neg] using hcone z hz)
    have hfuture := chronologyActualFrame_chord H.g H.timeDirection p₀ L z₀ P
      (convex_closedBall _ _) hmap 0 v h0 hvP
      (fun z hz => by simpa only [sub_zero] using hcone z hz)
    change TimelikePiece H.g H.timeDirection (F u) (F 0) at hpast
    change TimelikePiece H.g H.timeDirection (F 0) (F v) at hfuture
    rw [hF0] at hpast hfuture
    exact ⟨⟨F u,huW,Relation.TransGen.single hpast⟩,
      ⟨F v,hvW,Relation.TransGen.single hfuture⟩⟩
  constructor <;> apply mem_closure_iff.mpr
  · intro W hW hpW
    obtain ⟨O,hO,hWO⟩ := isOpen_induced_iff.mp hW
    have hpO : p₀ ∈ O := by
      change p ∈ (Subtype.val : H.outside → M) ⁻¹' O
      rwa [hWO]
    obtain ⟨⟨y,hy,hyp⟩,_⟩ := hpa (O ∩ H.outside)
      (hO.inter H.actualOutside_isOpen) ⟨hpO,p.property⟩
    refine ⟨⟨y,hy.2⟩,?_,hyp⟩
    rw [← hWO]
    exact hy.1
  · intro W hW hpW
    obtain ⟨O,hO,hWO⟩ := isOpen_induced_iff.mp hW
    have hpO : p₀ ∈ O := by
      change p ∈ (Subtype.val : H.outside → M) ⁻¹' O
      rwa [hWO]
    obtain ⟨_,⟨y,hy,hpy⟩⟩ := hpa (O ∩ H.outside)
      (hO.inter H.actualOutside_isOpen) ⟨hpO,p.property⟩
    refine ⟨⟨y,hy.2⟩,?_,hpy⟩
    rw [← hWO]
    exact hy.1

end EMClassification

open Set Filter
open scoped Manifold Topology ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Closure of the graph of the original finite-piece causal relation
from the original compact diamonds and actual local chronological
approximation. In particular no weaker curve class enters the statement. -/
theorem ClassificationInput.actualRelativeCausal_closedGraph_of_localChronology
    (H : ClassificationInput (M:=M) (S:=S))
    (hloc : ∀ p : H.outside,
      p ∈ closure {z : H.outside | Chronological H.g H.timeDirection z.val p.val} ∧
      p ∈ closure {z : H.outside | Chronological H.g H.timeDirection p.val z.val}) :
    IsClosed {z : H.outside × H.outside |
      CausalIn H.g H.timeDirection H.outside z.1 z.2} := by
  let _ : T2Space M := H.hausdorff
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  let J := CausalIn H.g H.timeDirection H.outside
  let R : Set (H.outside × H.outside) := {z | J z.1 z.2}
  let P (q : H.outside) := {p : H.outside | Chronological H.g H.timeDirection p.val q.val}
  let F (p : H.outside) := {q : H.outside | Chronological H.g H.timeDirection p.val q.val}
  have hoP (q : H.outside) : IsOpen (P q) :=
    (chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q.val).preimage continuous_subtype_val
  have hoF (p : H.outside) : IsOpen (F p) :=
    (chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction p.val).preimage continuous_subtype_val
  have hJ {p q : H.outside} (h : q ∈ F p) : J p q :=
    chronological_to_relative_actual H.g H.timeDirection A h p.property q.property
  have hclosed (p q : H.outside) : IsClosed {r : H.outside | J p r ∧ J r q} :=
    (H.globally_hyperbolic.2 p q).isClosed
  change IsClosed R
  apply isClosed_of_closure_subset
  rintro ⟨p,q⟩ hpq
  obtain ⟨r,_,hr⟩ := mem_closure_iff_nhds.mp (hloc q).2 univ univ_mem
  have hp' (u : H.outside) (hu : u ∈ P p) : J u q := by
    let D : Set H.outside := {v | J u v ∧ J v r}
    have hqD : q ∈ closure D := by
      apply mem_closure_iff_nhds.mpr
      intro V hV
      have hN : F u ×ˢ (P r ∩ V) ∈ 𝓝 (p,q) :=
        prod_mem_nhds ((hoF u).mem_nhds hu)
          (Filter.inter_mem ((hoP r).mem_nhds hr) hV)
      obtain ⟨v,hv,hvJ⟩ := mem_closure_iff_nhds.mp hpq _ hN
      change J v.1 v.2 at hvJ
      exact ⟨v.2,hv.2.2,(hJ hv.1).trans hvJ,hJ hv.2.1⟩
    have hqD' : q ∈ D := by
      rw [(hclosed u r).closure_eq] at hqD
      exact hqD
    exact hqD'.1
  obtain ⟨l,_,hl⟩ := mem_closure_iff_nhds.mp (hloc p).1 univ univ_mem
  let D : Set H.outside := {z | J l z ∧ J z q}
  have hpD : p ∈ closure D := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨z,hz,hzp⟩ := mem_closure_iff_nhds.mp (hloc p).1 (F l ∩ V)
      (Filter.inter_mem ((hoF l).mem_nhds hl) hV)
    exact ⟨z,hz.2,hJ hz.1,hp' z hzp⟩
  have hpD' : p ∈ D := by
    rw [(hclosed l q).closure_eq] at hpD
    exact hpD
  exact hpD'.2

/-- The actual finite-piece causal reach relation on the original exterior is closed. -/
theorem ClassificationInput.actualRelativeCausal_closedGraph
    (H : ClassificationInput (M:=M) (S:=S)) :
    IsClosed {z : H.outside × H.outside |
      CausalIn H.g H.timeDirection H.outside z.1 z.2} :=
  H.actualRelativeCausal_closedGraph_of_localChronology H.actualRelative_localChronology

end EMClassification

#print axioms EMClassification.ClassificationInput.actualRelative_localChronology
#print axioms EMClassification.ClassificationInput.actualRelativeCausal_closedGraph_of_localChronology
#print axioms EMClassification.ClassificationInput.actualRelativeCausal_closedGraph
