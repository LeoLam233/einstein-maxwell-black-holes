import TOD6_OTHER_END_ACTUAL_INCOMING_SAME_LIFTED_SPHERE_R2
import TOD6_OTHER_END_ACTUAL_INCOMING_FIRST_RADIAL_NEGATIVE
import TOD6_OTHER_END_ACTUAL_ATTAINED_RETURN_ENDPOINTS_NORMAL
import TOD6_OTHER_END_ACTUAL_RETURN_SPHERE_TIMES_SCREEN_JETS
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
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- The original incoming cutoff sphere produces the positive
two-screen budget on the very first link of the true return ray.
Neither the radial sign nor orthogonality is added as a premise. -/
theorem other_end_actual_initial_return_first_leg_produces_positive_screen
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hB : IsCompact B) (hne : B.Nonempty)
    (hTail₀ : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (hSphere : B = range (H.actualSphereChart hR)) (hGood : H.GoodSphere R)
    (hTube : IsClosed (H.closedTube R))
    (p : H.outside) {a b q : actualPathClassCover o}
    (hq : H.coverPoint o q = p.val)
    (hExt : actualPathClassProjection o q ∉ H.closedTube R)
    (u₀ : ActualEndUnitSphere)
    (ha : actualPathClassProjection o a =
      H.sphereAt hR (-(H.otherEndActualBackwardArrival B p)) u₀)
    (L : H.NormalLeg o a b) (hN : L.world = 0) (hBuf : H.coverReach o b q) :
    ∃ A : Set (actualPathClassCover o), otherEndScreenArrival (H:=H) A a L.k0 ∧
      ∀ a' ∈ A, ∃ z ∈ B, H.coverPoint o a' =
        H.flow.eval (-(H.otherEndActualBackwardArrival B p)) z.val := by
  let s := -(H.otherEndActualBackwardArrival B p)
  obtain ⟨J,hJ,hJP,hStart,hAch⟩ :=
    H.other_end_actual_incoming_attainer_has_same_lifted_original_sphere x hx hR
      B hB hne hTail₀ hSphere p u₀ ha hq
  change H.actualCoverOrbitEval o s (J u₀) = a at hStart
  subst a
  let Jt := H.actualCoverOrbitEval o s ∘ J
  have hJt : Continuous Jt := (H.actualCoverOrbitEval_continuous o).comp (continuous_const.prodMk hJ)
  have hRead (u : ActualEndUnitSphere) :
      H.coverPoint o (Jt u) = H.tailSweep (s,R • u.val) := by
    change (actualPathClassProjection o (H.actualCoverOrbitEval o s (J u))).val = _
    rw [H.actualCoverOrbitEval_projection]
    have hu := congrFun hJP u
    change actualPathClassProjection o (J u) = H.actualSphereChart hR u at hu
    rw [hu]
    exact congrArg (H.flow.eval s) (H.actualSphereChart_val hR u)
  have hEvery (a' : actualPathClassCover o) (ha' : a' ∈ range Jt) :
      ∃ z ∈ B, H.coverPoint o a' = H.flow.eval s z.val := by
    obtain ⟨u,rfl⟩ := ha'
    refine ⟨H.actualSphereChart hR u,hSphere.symm ▸ mem_range_self u,?_⟩
    rw [hRead]
    exact congrArg (H.flow.eval s) (H.actualSphereChart_val hR u).symm
  have hCut (u : ActualEndUnitSphere) : actualPathClassProjection o (J u) ∈ H.cutInExterior := by
    have hu := congrFun hJP u
    change actualPathClassProjection o (J u) = H.actualSphereChart hR u at hu
    rw [hu]
    exact (H.actualTailCut ⟨R • u.val,lt_of_lt_of_eq hR (H.actualSphereRadius_eq hR u).symm⟩).property
  have hTail (u : ActualEndUnitSphere) : H.coverPoint o (J u) ∈ endTail H.selectedEnd.ι H.R :=
    hTail₀ _ ((show actualPathClassProjection o (J u) = H.actualSphereChart hR u from congrFun hJP u).symm ▸
      (hSphere.symm ▸ mem_range_self u))
  have hNormal (w : SpaceModel) (hw : inner ℝ u₀.val w = 0) :
      H.g (H.coverPoint o (Jt u₀)) L.k0 (H.tailSpatial s (R • u₀.val) w) = 0 := by
    let f := H.flow.eval s ∘ H.selectedEnd.ι
    have he (u : ActualEndUnitSphere) : H.coverPoint o (Jt u) = f (R • u.val) := hRead u
    have hd : MDifferentiableAt CutModel STModel f (R • u₀.val) :=
      ((H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)).comp _
      (actualSphereEnd_differentiable hR u₀)
    obtain ⟨c,hc,hMem⟩ := actualSphereTangentLift hR Jt hJt f he u₀ hd w hw
    exact H.other_end_actual_attaining_incoming_initial_sphere_orthogonal x hx B hB hne hTail₀
      p L hN hBuf hq hc (fun t => hEvery _ (hMem t))
  obtain ⟨D⟩ := H.tailSheet_exists o hR J hJ hJP
  have hRad := other_end_actual_incoming_attaining_first_leg_radial_negative D hTube hCut hTail
    u₀ s q b hExt hAch L hN hBuf (hGood.floor u₀) hNormal
  exact ⟨range Jt,hGood.other_end_initial_variation_on_any_actual_sphere_time
    s Jt hJt hRead u₀ L.k0 (L.k0_sq.trans hN) hNormal hRad,hEvery⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_initial_return_first_leg_produces_positive_screen