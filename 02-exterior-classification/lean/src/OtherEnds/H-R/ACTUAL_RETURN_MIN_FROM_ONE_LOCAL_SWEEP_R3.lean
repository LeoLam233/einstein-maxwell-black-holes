import TOD6_OTHER_END_ACTUAL_INCOMING_AT_OUTGOING_TRUE_START
import TOD6_OTHER_END_ACTUAL_INITIAL_RETURN_SCREEN_PRODUCER
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_SCREEN_PATCH_MESH_R4
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

/-- Combine the actual attaining normal chains, both physical
sphere signs, and the marked local spacelike sweep. Only the local
sweep geometry at the original minimum remains as an input. -/
theorem other_end_actual_return_minimum_from_local_sweep_with_attaining_buffers
    (H : ClassificationInput (M:=M) (S:=S)) (o : H.outside)
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hB : IsCompact B) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (hSphere : B = range (H.actualSphereChart hR)) (hGood : H.GoodSphere R)
    (hTube : IsClosed (H.closedTube R))
    (K : Set H.outside) (p : H.outside) (hFuture : p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hExt : p ∉ H.closedTube R)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
      H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q)
    (hLocal : ∀ {a q b : actualPathClassCover o}, H.coverPoint o q = p.val →
      ∀ (L : H.NormalLeg o a q) (R' : H.NormalLeg o q b), L.world = 0 → R'.world = 0 →
      ∀ (A₀ A₁ : H.outside), A₀ ∈ B → A₁ ∈ B →
      CausalReach H.g H.timeDirection
        (H.flow.eval (-(H.otherEndActualBackwardArrival B p)) A₀.val) (H.coverPoint o a) →
      CausalReach H.g H.timeDirection (H.coverPoint o b)
        (H.flow.eval (H.otherEndActualForwardArrival B p) A₁.val) →
      ∃ (P : Set (actualPathClassCover o)) (s : ℝ),
        0 < s ∧ R'.k0 = s • L.k1 ∧ Nonempty (OtherEndMarkedPatchGeometry L R' P) ∧
        ∀ a ∈ P, ∃ z ∈ K, ∃ t : ℝ, H.coverPoint o a = H.flow.eval t z.val) : False := by
  obtain ⟨E,a,u₀,hEp,hEt,ha,hLeft,hNe,hNoIn⟩ :=
    H.other_end_actual_incoming_null_chain_at_forward_original_ray_start
      x hx hR B hB hSphere hne hTail p o hFuture hExt
  obtain ⟨a₁,a₂,L₀,L,hL₀,hL,hPre⟩ := H.other_end_actual_prompt_null_chain_has_first_last_and_middle
    o hLeft hNe hNoIn
  obtain ⟨b₀,b₁,R₀,R₁,hR₀,hR₁,hPost⟩ := H.other_end_actual_prompt_null_chain_has_first_last_and_middle
    o E.light_chain.to_reflTransGen E.distinct (E.achronal E.final)
  have forget {d e : actualPathClassCover o}
      (hr : ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection o) d e) :
      CausalReach H.g H.timeDirection (H.coverPoint o d) (H.coverPoint o e) := by
    have hh := actualCoverProjectedReach_forget H.g H.timeDirection H.outside
      (actualPathClassProjection o) hr
    suffices collapse : ∀ {v w : H.outside}, CausalIn H.g H.timeDirection H.outside v w →
        CausalReach H.g H.timeDirection v.val w.val from collapse hh
    intro v w hh'
    induction hh' with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih =>
        obtain ⟨c,h0,h1,_,hC,hDer⟩ := hStep
        exact ih.tail ⟨c,h0,h1,hC,hDer⟩
  have hl := forget (L₀.link.trans (ActualFirstConnector.null_prefix hPre))
  have hr := forget ((ActualFirstConnector.null_prefix hPost).trans R₁.link)
  change CausalReach H.g H.timeDirection (actualPathClassProjection o a).val _ at hl
  change CausalReach H.g H.timeDirection _ (actualPathClassProjection o E.finish).val at hr
  rw [ha] at hl
  rw [E.finish_proj,hEt] at hr
  obtain ⟨P,s,hs,hAlign,⟨D⟩,hPatch⟩ :=
    hLocal hEp L R₀ hL hR₀ (H.actualSphereChart hR u₀) (H.actualSphereChart hR E.final)
      (hSphere.symm ▸ mem_range_self u₀) (hSphere.symm ▸ mem_range_self E.final) hl hr
  have hBufL := Relation.ReflTransGen.trans (ActualFirstConnector.null_prefix hPre) L.link
  obtain ⟨A,hA,hSource⟩ :=
    other_end_actual_initial_return_first_leg_produces_positive_screen
      x hx hR B hB hne hTail hSphere hGood hTube p hEp E.external u₀ ha L₀ hL₀ hBufL
  let J := H.actualCoverOrbitEval o E.time ∘ E.last
  have hJ : Continuous J := (H.actualCoverOrbitEval_continuous o).comp (continuous_const.prodMk E.last_cont)
  have he (u : ActualEndUnitSphere) : H.coverPoint o (J u) = H.tailSweep (E.time,R • u.val) := by
    exact congrArg (H.flow.eval E.time)
      ((congrArg Subtype.val (congrFun E.last_proj u)).trans (H.actualSphereChart_val hR u))
  have hDest (u : ActualEndUnitSphere) : ∃ z ∈ B,
      H.coverPoint o (J u) = H.flow.eval (H.otherEndActualForwardArrival B p) z.val := by
    refine ⟨H.actualSphereChart hR u,hSphere.symm ▸ mem_range_self u,?_⟩
    rw [he,←hEt]
    exact congrArg (H.flow.eval E.time) (H.actualSphereChart_val hR u).symm
  have hBufR := Relation.ReflTransGen.trans R₀.link (ActualFirstConnector.null_prefix hPost)
  have hn := E.end_normal R₁ hBufR
  have hRad := E.final_radial_pos R₁ hBufR hTube (hGood.floor E.final)
  exact other_end_actual_return_minimum_excluded_by_same_prompt_screen_geometry
    x hx B hB hne hTail K p hMin A P hSource hPatch L₀ L R₀ hL₀ hL hR₀ hA
    hPre hPost hNoIn D s hs hAlign hGood E.time J hJ he hDest E.final R₁ hR₁
    (E.achronal E.final) hn hRad

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_return_minimum_from_local_sweep_with_attaining_buffers
