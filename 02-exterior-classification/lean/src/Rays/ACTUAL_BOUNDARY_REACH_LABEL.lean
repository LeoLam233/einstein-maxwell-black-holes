import RAY_ACTUAL_SPHERE_COVERAGE

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} (x₀ : H.outside)
    {R : ℝ} {hR : H.R < R} {t : ℝ} {p : H.outside}

/-- In the true boundary, an already specified reachable sphere
label can be used in the actual chain construction. -/
theorem actualSphereRay_of_boundary_reach (hp : p.val ∈ H.raySheet hR t)
    (a : ActualEndUnitSphere)
    (ha : CausalIn H.g H.timeDirection H.outside p (H.sphereAt hR t a)) :
    ∃ E : H.ActualSphereRay x₀ hR, H.coverPoint x₀ E.start = p.val ∧
      E.time = t ∧ E.final = a := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  obtain ⟨x,hx,_,hn⟩ := H.spherePast_frontier hp.2 hp.1.1
  have hxp : x = p := Subtype.ext hx
  obtain ⟨u,hu⟩ := actualPathCoverProjection_surjective x₀ (H.actualSphereChart hR a)
  obtain ⟨L,hL,_,_⟩ := H.actualSphere_lifts x₀ hR a
  let i := (⟨u,hu⟩ : {z : actualPathClassCover x₀ // actualPathClassProjection x₀ z = H.actualSphereChart hR a})
  have hproj (v : ActualEndUnitSphere) :
      actualPathClassProjection x₀ (H.actualCoverOrbitEval x₀ t (L i v)) = H.sphereAt hR t v := by
    rw [H.actualCoverOrbitEval_projection]
    exact congrArg (fun z => H.actualCoverOrbitClock z t) (congrFun (hL i).2.1 v)
  obtain ⟨b,hb,hj⟩ := H.actualCover_lift_reach_back x₀ ha _ (hproj a)
  have hp' : H.coverPoint x₀ b = p.val := congrArg Subtype.val hb
  have hout : actualPathClassProjection x₀ b ∉ H.closedTube R :=
    fun h => hp.1.2 ⟨_,h,hp'⟩
  have hno (v : ActualEndUnitSphere) :
      ¬ H.coverStrict x₀ b (H.actualCoverOrbitEval x₀ t (L i v)) := by
    intro hf
    have he := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection x₀) hf
    rw [hb,hproj v,← hxp] at he
    exact hn v he
  exact ⟨⟨b,L i,(hL i).1,(hL i).2.1,a,t,hout,hj,hno⟩,hp',rfl,rfl⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.actualSphereRay_of_boundary_reach
