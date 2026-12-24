import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_original_stationary_flow_eventually_translates_an_entire_compact_genuine_future_horizon_set_into_the_chronological_future_of_the_same_exterior_point_and_the_past_set_into_its_past
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (pD:p∈H.outside) (KP KM:Set M)
    (cP:IsCompact KP) (cM:IsCompact KM) (hP:KP⊆H.Hplus) (hM:KM⊆H.Hminus):
    ∃T>0,∀s:ℝ,T≤s→(∀q∈KP,Chronological H.g H.timeDirection p (H.flow.eval s q)) ∧
      ∀q∈KM,Chronological H.g H.timeDirection (H.flow.eval (-s) q) p:=by
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let ℓ:=fun t:ℝ=>H.flow.eval t (H.selectedEnd.ι x)
  let R:=Chronological H.g H.timeDirection
  have line {a b:ℝ}(ab:a<b):R (ℓ a) (ℓ b):=
    actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator (H.selectedEnd.ι x)
      (H.futureGeneratorOnOriginalTailOrbit (show H.selectedEnd.ι x∈endTail H.selectedEnd.ι H.R from ⟨x,hx,rfl⟩)) ab
  obtain ⟨_,_,_,comm⟩:=H.horizon_actual_fixed_line_barrier_and_communication x hx
  obtain ⟨⟨u,up⟩,⟨v,pv⟩⟩:=comm p pD
  obtain ⟨hp,hf⟩:=H.chronoOriginalTail_eq_sameLine x hx
  let U:=fun a:ℝ=>{q|R (ℓ a) q}
  let V:=fun a:ℝ=>{q|R q (ℓ a)}
  have ou(a:ℝ):IsOpen (U a):=chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction (ℓ a)
  have ov(a:ℝ):IsOpen (V a):=chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction (ℓ a)
  have coversP:KP⊆⋃a:ℝ,U a:=by
    intro q hq
    have vis:q∈chronoFuture H.g H.timeDirection H.saturatedEnd:=(hP hq).2
    have h:q∈chronoFuture H.g H.timeDirection (range ℓ):=hf ▸ vis
    obtain ⟨_,⟨a,rfl⟩,b⟩:=h;exact mem_iUnion.mpr ⟨a,b⟩
  have coversM:KM⊆⋃a:ℝ,V a:=by
    intro q hq
    have vis:q∈chronoPast H.g H.timeDirection H.saturatedEnd:=(hM hq).2
    have h:q∈chronoPast H.g H.timeDirection (range ℓ):=hp ▸ vis
    obtain ⟨_,⟨a,rfl⟩,b⟩:=h;exact mem_iUnion.mpr ⟨a,b⟩
  have before {a b:ℝ}(le:a≤b):U b⊆U a:=by
    rcases le.lt_or_eq with st|e
    · exact fun q h=>(line st).trans h
    · rw [e]
  have after {a b:ℝ}(le:a≤b):V a⊆V b:=by
    rcases le.lt_or_eq with st|e
    · exact fun q h=>h.trans (line st)
    · rw [e]
  have dP:Directed (· ⊆ ·) U:=fun a b=>⟨min a b,before (min_le_left _ _),before (min_le_right _ _)⟩
  have dM:Directed (· ⊆ ·) V:=fun a b=>⟨max a b,after (le_max_left _ _),after (le_max_right _ _)⟩
  obtain ⟨a,ha⟩:=cP.elim_directed_cover U ou coversP dP
  obtain ⟨b,hb⟩:=cM.elim_directed_cover V ov coversM dM
  let T:=max (max (v-a) (b-u)) 0+1
  have boundP:v-a<T:=lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have boundM:b-u<T:=lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have tp:0<T:=lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨T,tp,?_⟩
  intro s hs
  constructor
  · intro q hq
    have raw:=H.stationary_chronological s (ha hq)
    change R (H.flow.eval s (H.flow.eval a (H.selectedEnd.ι x))) (H.flow.eval s q) at raw
    rw [← H.flow.add] at raw
    exact pv.trans ((line (show v<s+a by linarith)).trans raw)
  · intro q hq
    have raw:=H.stationary_chronological (-s) (hb hq)
    change R (H.flow.eval (-s) q) (H.flow.eval (-s) (H.flow.eval b (H.selectedEnd.ι x))) at raw
    rw [← H.flow.add] at raw
    exact raw.trans ((line (show -s+b<u by linarith)).trans up)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_stationary_flow_eventually_translates_an_entire_compact_genuine_future_horizon_set_into_the_chronological_future_of_the_same_exterior_point_and_the_past_set_into_its_past
