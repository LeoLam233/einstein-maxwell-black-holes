import TOD6_OTHER_END_ACTUAL_C30R_TRANSLATING_THE_ACTUAL_COMPACT_ZERO_CLOCK_EXPONENTIAL_COLLAR_PRODUCES_ONE_ALL_TIME_RADIUS_AND_PRESERVES_THE_ORIGINAL_FIELDS_AND_KILLING_CLOCK_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
import TOD6_ACTUAL_STATIONARY_FLIGHT
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- One positive radius of the *original* transverse geodesic exists for
every label and every material clock time. The radius is first obtained
from genuine unit-speed geodesic flights near the compact zero level;
stationary transport then propagates actual flights, not a value of a
total exponential outside its existence domain. -/
theorem the_compact_true_clock_level_and_its_own_equivariant_outward_normals_have_one_common_two_sided_original_spacetime_exponential_on_the_whole_unbounded_material_sheet
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)
    (V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w))
    (move:∀s w,H.stationaryPhase s (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2)))
    (native:∀y:C,∃p:M,V (0,y)∈(extChartAt STModel p).source ∧
      ContinuousAt (fun b:C=>V (0,b)) y ∧ ContinuousAt (fun b:C=>extChartAt STModel p (V (0,b))) y ∧
      ContinuousAt (fun b:C=>chartForward p (V (0,b)) (N (0,b))) y):
    let Λ:=fun (r:ℝ) (w:ℝ×C)=>(V w,r • N w)
    let E:=fun (r:ℝ) (w:ℝ×C)=>H.actualExpBase (Λ r w)
    ∃δ:ℝ,0<δ ∧ ∀r∈Ioo (-δ) δ,∀w:ℝ×C,
      H.Flight 1 (Λ r w) (H.actualExpPhase (Λ r w)) ∧
      (∀s,H.actualExpPhase (Λ r (w.1+s,P.eval s w.2))=H.stationaryPhase s (H.actualExpPhase (Λ r w))) ∧
      (∀s,E r (w.1+s,P.eval s w.2)=H.flow.eval s (E r w)) ∧
      velocity (fun s:ℝ=>E r (w.1+s,P.eval s w.2)) 0=H.T (E r w) ∧
      ∀s,∀u v:TVec (E r w),
        let D:=mfderiv STModel STModel (H.flow.eval s) (E r w)
        H.g (E r (w.1+s,P.eval s w.2)) (D u) (D v)=H.g (E r w) u v ∧
        H.F (E r (w.1+s,P.eval s w.2)) (D u) (D v)=H.F (E r w) u v:=by
  intro Λ E
  let good:Set (ℝ×C):={z|∃v,H.Flight 1 (Λ z.1 (0,z.2)) v}
  have germ(y:C):good∈𝓝 ((0:ℝ),y):=by
    obtain ⟨p,src,base,co,cn⟩:=native y
    let e:=extChartAt STModel p
    let a:=e (V (0,y))
    obtain ⟨B⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) a (e.map_source src)
    let U:=fun z:ℝ×C=>(e (V (0,z.2)),z.1 • chartForward p (V (0,z.2)) (N (0,z.2)))
    let f₁:C→SpaceTimeModel:=fun a=>e (V (0,a))
    let f₂:C→SpaceTimeModel:=fun a=>chartForward p (V (0,a)) (N (0,a))
    let snd:ℝ×C→C:=Prod.snd
    have c₁:ContinuousAt f₁ y:=co
    have c₂:ContinuousAt f₂ y:=cn
    have cs:ContinuousAt snd ((0:ℝ),y):=continuousAt_snd
    have co':ContinuousAt (f₁∘snd) ((0:ℝ),y):=c₁.comp cs
    have cn':ContinuousAt (f₂∘snd) ((0:ℝ),y):=c₂.comp cs
    have rs:ContinuousAt (fun z:ℝ×C=>z.1) ((0:ℝ),y):=continuousAt_fst
    have cur:ContinuousAt U ((0:ℝ),y):=co'.prodMk (rs.smul cn')
    have zero:U (0,y)=(a,0):=Prod.ext rfl (zero_smul ℝ _)
    have near:=cur.preimage_mem_nhds (B.domain_open.mem_nhds (show U (0,y)∈B.domain from zero ▸ B.domain_mem))
    let base₀:C→M:=fun u=>V (0,u)
    have cb:ContinuousAt (base₀∘snd) ((0:ℝ),y):=base.comp cs
    have nearSrc:e.source∈𝓝 ((base₀∘snd) ((0:ℝ),y)):=(isOpen_extChartAt_source (I:=STModel) p).mem_nhds src
    have inchart:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),V (0,z.2)∈e.source:=cb.preimage_mem_nhds nearSrc
    filter_upwards [near,inchart] with z hz hs
    have eq:U z=phaseIn p (Λ z.1 (0,z.2)):=Prod.ext rfl ((chartForward p (V (0,z.2))).map_smul z.1 _).symm
    have back:phaseOut p (U z)=Λ z.1 (0,z.2):=by rw [eq];exact phaseOut_in p hs
    have flight:=H.actualChartIVP_unitFlight p B (Subset.refl _) hz
    exact ⟨_,back ▸ flight⟩
  let O:=interior good
  have cover(y:C):((0:ℝ),y)∈O:=mem_interior_iff_mem_nhds.mpr (germ y)
  obtain ⟨δ,positive,all⟩:=H.the_true_exponential_collar_from_a_compact_zero_clock_level_has_one_radius_for_the_whole_stationary_sheet_and_reproduces_the_same_spacetime_fields_and_original_Killing_generator_at_every_radius P (fun r y=>E r (0,y)) O isOpen_interior cover
  have push(s r:ℝ)(w:ℝ×C):H.stationaryPhase s (Λ r w)=Λ r (w.1+s,P.eval s w.2):=by
    have sc:=congrArg (phaseScale r) (move s w)
    change (H.flow.eval s (V w),H.framePush s (V w) (r • N w))=_
    have mul:= (H.framePush s (V w)).map_smul r (N w)
    exact (congrArg (fun v:SpaceTimeModel=>(H.flow.eval s (V w),v)) mul).trans sc
  refine ⟨δ,positive,?_⟩
  intro r hr w
  let y:=P.eval (-w.1) w.2
  have fit:(r,y)∈good:=interior_subset (all r (abs_lt.mpr hr) w.1 w.2).1
  obtain ⟨v,hv⟩:=fit
  have origin:((0:ℝ)+w.1,P.eval w.1 y)=w:=by
    apply Prod.ext (zero_add w.1)
    change P.eval w.1 (P.eval (-w.1) w.2)=w.2
    rw [←P.add,add_neg_cancel,P.zero]
  have flight:H.Flight 1 (Λ r w) (H.stationaryPhase w.1 v):=by
    have h:=H.stationaryPhase_flight w.1 hv
    rw [push,origin] at h
    exact h
  have ff:H.Flight 1 (Λ r w) (H.actualExpPhase (Λ r w)):=by
    rw [H.actualExpPhase_eq_of_true_flight flight];exact flight
  have eq(s:ℝ):H.actualExpPhase (Λ r (w.1+s,P.eval s w.2))=H.stationaryPhase s (H.actualExpPhase (Λ r w)):=by
    have h:=H.stationaryPhase_flight s ff
    rw [push] at h
    exact H.actualExpPhase_eq_of_true_flight h
  have event(s:ℝ):E r (w.1+s,P.eval s w.2)=H.flow.eval s (E r w):=congrArg Prod.fst (eq s)
  have vl:(fun s:ℝ=>E r (w.1+s,P.eval s w.2))=(fun s:ℝ=>H.flow.eval s (E r w)):=funext event
  refine ⟨ff,eq,event,?_,?_⟩
  · rw [vl,(H.complete_generator (E r w)).2,H.flow.zero]
  · intro s u v D;rw [event]
    exact ⟨((H.metric_stationary s).2 (E r w) u v).symm,((H.field_stationary s).2 (E r w) u v).symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_compact_true_clock_level_and_its_own_equivariant_outward_normals_have_one_common_two_sided_original_spacetime_exponential_on_the_whole_unbounded_material_sheet
