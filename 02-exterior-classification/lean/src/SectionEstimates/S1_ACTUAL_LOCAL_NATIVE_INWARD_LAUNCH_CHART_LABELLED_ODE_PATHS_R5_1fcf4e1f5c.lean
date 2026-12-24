import TOD4_TOD5_S1_ACTUAL_SAME_INWARD_MOTION_DERIVATIVE_READS_ONE_PHYSICAL_VECTOR_IN_EVERY_RECEIVING_CHART_R2
import TOD4_TOD5_S1_ACTUAL_SAME_INWARD_FIELD_HAS_FORWARD_LABEL_UNIQUENESS_AND_BACKWARD_LABEL_READBACK_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A genuinely labelled positive-time path for a fixed actual
inward field, read as the same physical curve in every original
receiving chart. -/
structure ActualS1OriginalInwardODEPath
    (H : ClassificationInput (M:=M) (S:=S))
    (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (v : (x : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))→TVec x.point)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (r : ℝ) where
  r0 : 0<r
  f : ℝ→M
  b : Icc (0:ℝ) r→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  bc : Continuous b
  initial : b ⟨0,le_rfl,r0.le⟩=l
  read : ∀ s,(b s).point=f s.val
  kept : ∀ s,b s∈O∧(0<s.val→(b s).point∈H.outside)
  fc : ∀ s : Icc (0:ℝ) r,ContinuousAt f s.val
  jet : ∀ (s : Icc (0:ℝ) r) (p : M),(b s).point∈(extChartAt STModel p).source→
    HasDerivAt ((extChartAt STModel p)∘f) (chartForward p (b s).point (v (b s))) s.val

namespace ActualS1OriginalInwardODEPath
variable {H : ClassificationInput (M:=M) (S:=S)}
variable {O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))}
variable {v : (x : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))→TVec x.point}
variable {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)} {r : ℝ}

/-- Restricting the clock does not reparametrize the old path. -/
def restrict (P : ActualS1OriginalInwardODEPath H O v l r) (s : ℝ) (s0 : 0<s) (sr : s≤r) :
    ActualS1OriginalInwardODEPath H O v l s := by
  let i : Icc (0:ℝ) s→Icc (0:ℝ) r := fun t=>⟨t.val,t.property.1,t.property.2.trans sr⟩
  exact ⟨s0,P.f,P.b∘i,P.bc.comp (continuous_subtype_val.subtype_mk _),P.initial,
    fun t=>P.read (i t),fun t=>P.kept (i t),fun t=>P.fc (i t),fun t=>P.jet (i t)⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Forward uniqueness and reverse readback for two already
registered, genuine labelled physical paths. -/
theorem actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time
    {l' : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)} {s : ℝ}
    (P : ActualS1OriginalInwardODEPath H O v l r) (Q : ActualS1OriginalInwardODEPath H O v l' s)
    (smooth : ∀ x∈O,∀ p : M,x.point∈(extChartAt STModel p).source→
        let e := extChartAt STModel p
        ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 A (e x.point) ∧
          (fun y=>chartForward p y.point (v y))=ᶠ[𝓝 x](fun y=>A (e y.point))) :
    (l=l'→EqOn P.f Q.f (Ioo (0:ℝ) (min r s)))∧
    (∀ t∈Ioo (0:ℝ) (min r s),P.f t=Q.f t→l=l') := by
  let t := min r s
  have t0 : 0<t := lt_min P.r0 Q.r0
  let P' := P.restrict t t0 (min_le_left _ _)
  let Q' := Q.restrict t t0 (min_le_right _ _)
  obtain ⟨F,B⟩ := H.actualS1_original_inward_motion_is_unique_and_interior_snapshots_recover_initial_labels t t0
    O v P'.b Q'.b P'.bc Q'.bc P'.f Q'.f (fun u=>⟨P'.read u,Q'.read u⟩)
    (fun u=>⟨(P'.kept u).1,(Q'.kept u).1,fun p=>⟨(P'.kept u).2 p,(Q'.kept u).2 p⟩⟩)
    (fun u=>⟨P'.fc u,Q'.fc u⟩) smooth P'.jet Q'.jet
  refine ⟨fun E=>F (P'.initial.trans (E.trans Q'.initial.symm)),fun u U E=>?_⟩
  exact P'.initial.symm.trans ((B u U E).trans Q'.initial)

end ActualS1OriginalInwardODEPath

/-- Read one genuine local native motion as a complete path object
for the labelled source-compatible assembly. -/
theorem ClassificationInput.actualS1_same_local_inward_launch_gives_its_original_all_chart_ode_path
    (H : ClassificationInput (M:=M) (S:=S))
    (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (v : (x : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))→TVec x.point)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (p : M) (z : ℝ→SpaceTimeModel) (r : ℝ) (r0 : 0<r)
    (b : Icc (0:ℝ) r→OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (bc : Continuous b) (init : b ⟨0,le_rfl,r0.le⟩=l)
    (kept : ∀ s,b s∈O∧(0<s.val→(b s).point∈H.outside))
    (read : ∀ s,(b s).point∈(extChartAt STModel p).source∧
      extChartAt STModel p (b s).point=z s.val)
    (der : ∀ s : Icc (0:ℝ) r,HasDerivAt z (chartForward p (b s).point (v (b s))) s.val) :
    ∃ P : ActualS1OriginalInwardODEPath H O v l r,P.b=b∧P.f=(extChartAt STModel p).symm∘z := by
  let e := extChartAt STModel p
  let f := e.symm∘z
  have E (s : Icc (0:ℝ) r) : f s.val=(b s).point := by
    change e.symm (z s.val)=(b s).point
    rw [←(read s).2,e.left_inv (read s).1]
  have Z (s : Icc (0:ℝ) r) : z s.val∈e.target := by
    rw [←(read s).2]
    exact e.map_source (read s).1
  have F (s : Icc (0:ℝ) r) :
      ContinuousAt f s.val ∧ ∀ q : M,(b s).point∈(extChartAt STModel q).source→
        HasDerivAt ((extChartAt STModel q)∘f) (chartForward q (b s).point (v (b s))) s.val := by
    have transport (q x y : M) (h : x=y) (u : TVec y) :
        chartForward q x (h.symm ▸ u)=chartForward q y u := by
      cases h
      rfl
    let w : TVec (f s.val) := (E s).symm ▸ v (b s)
    have W (q : M) : chartForward q (f s.val) w=chartForward q (b s).point (v (b s)) :=
      transport q (f s.val) (b s).point (E s) (v (b s))
    have N : HasDerivAt z (chartForward p (f s.val) w) s.val := by
      rw [W p]
      exact der s
    have D := H.actualS1_same_native_inward_motion_derivative_is_covariant_in_every_receiving_chart
      p z s.val (Z s) w N
    refine ⟨D.1,fun q Q=>?_⟩
    have X : f s.val∈(extChartAt STModel q).source := by rw [E s]; exact Q
    have J := D.2 q X
    change HasDerivAt ((extChartAt STModel q)∘f) (chartForward q (f s.val) w) s.val at J
    rwa [W q] at J
  exact ⟨⟨r0,f,b,bc,init,fun s=>(E s).symm,kept,fun s=>(F s).1,fun s=>(F s).2⟩,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.ActualS1OriginalInwardODEPath.actualS1_two_original_inward_paths_are_unique_and_read_back_on_their_shared_positive_time
#print axioms EMClassification.ClassificationInput.actualS1_same_local_inward_launch_gives_its_original_all_chart_ode_path
