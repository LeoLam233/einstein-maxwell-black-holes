import INPUT_FOUNDATION
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set Filter
open scoped Topology Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem actual_chronological_implies_causal_reach (g : MetricField M)
    (V : (p : M) → TVec p) {p q : M} (h : Chronological g V p q) :
    CausalReach g V p q := by
  have step {a b : M} (h' : TimelikePiece g V a b) : CausalPiece g V a b := by
    obtain ⟨γ,h0,h1,hc,hd⟩ := h'
    exact ⟨γ,h0,h1,hc,fun t ht =>
      ⟨(hd t ht).1,(hd t ht).2.1.le,(hd t ht).2.2⟩⟩
  induction h with
  | single hp => exact Relation.ReflTransGen.single (step hp)
  | tail _ hp ih => exact Relation.ReflTransGen.tail ih (step hp)

theorem ClassificationInput.actual_original_cut_closure_achronal
    (H : ClassificationInput (M:=M) (S:=S)) {p q : M}
    (hp : p ∈ closure (range H.cut.inclusion))
    (hq : q ∈ closure (range H.cut.inclusion))
    (hpq : p ≠ q) :
    ¬ Chronological H.g H.timeDirection p q := by
  let _ : T2Space M := H.hausdorff
  intro h
  have hF := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  have hq' : q ∈ ({p} : Set M)ᶜ := by simpa using Ne.symm hpq
  obtain ⟨y,hy,hys⟩ := mem_closure_iff_nhds.mp hq _ (inter_mem
    (hF.mem_nhds h) (isClosed_singleton.isOpen_compl.mem_nhds hq'))
  have hP := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction y
  have hp' : p ∈ ({y} : Set M)ᶜ := by
    simpa only [mem_compl_iff,mem_singleton_iff,ne_comm] using hy.2
  obtain ⟨x,hx,hxs⟩ := mem_closure_iff_nhds.mp hp _ (inter_mem
    (hP.mem_nhds hy.1) (isClosed_singleton.isOpen_compl.mem_nhds hp'))
  have he : x = y := H.cut.acausal x hxs y hys
    (actual_chronological_implies_causal_reach H.g H.timeDirection hx.1)
  exact hx.2 (by simpa using he)
end EMClassification
#print axioms EMClassification.actual_chronological_implies_causal_reach
#print axioms EMClassification.ClassificationInput.actual_original_cut_closure_achronal