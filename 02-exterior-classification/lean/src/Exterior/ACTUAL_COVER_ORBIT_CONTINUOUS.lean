import DOC_PATHCLASS_PREFIX_CONTINUOUS_R3
import DOC_ACTUAL_COVER_ORBIT_LEG_PREFIX_R4
import DOC_ACTUAL_PATHCLASS_IS_COVERING
import DOC_ACTUAL_COVER_SIGNED_HOMOTOPY_LIFT_R2
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED

open scoped Manifold
namespace EMClassification

private theorem actualPrefix_sigma {X : Type*} [TopologicalSpace X] {a x u v : X}
    (c : Path.Homotopic.Quotient a x) (l : Path x u) (r : Path x v)
    (e : u = v) (h : r.cast rfl e = l) :
    (⟨u,c.trans (Path.Homotopic.Quotient.mk l)⟩ : actualPathClassCover a) =
      ⟨v,c.trans (Path.Homotopic.Quotient.mk r)⟩ := by
  cases e
  rw [Path.cast_rfl_rfl] at h
  exact congrArg (fun q : Path x u => (⟨u,c.trans (Path.Homotopic.Quotient.mk q)⟩ :
    actualPathClassCover a)) h.symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCoverOrbitEval_continuous
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    @Continuous (ℝ × actualPathClassCover x0) (actualPathClassCover x0)
      (let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
       inferInstance) (actualPathCoverTopology x0)
      (fun a => H.actualCoverOrbitEval x0 a.1 a.2) := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let F (a : ℝ × H.outside) := H.actualCoverOrbitClock a.2 a.1
  have hF : Continuous F := by
    exact continuous_snd.comp H.actualOrbitActionMap_continuous
  refine actualCover_signedFlow_continuous_of_clockLifts (actualPathClassProjection x0)
    (actualPathCoverProjection_isCoveringMap x0) (actualPathCoverProjection_continuous x0)
    F hF (fun a => H.actualCoverOrbitEval x0 a.1 a.2)
    (H.actualCoverOrbitEval_projection x0) (H.actualCoverOrbitEval_zero x0) ?_
  intro a
  let p := H.actualCoverOrbitLeg a.2.1 a.1
  have h := actualPathClassPrefix_continuous x0 a.2.1 _ a.2.2 p
  have he : (fun s : unitInterval => H.actualCoverOrbitEval x0 ((s : ℝ)*a.1) a.2) =
      (fun s : unitInterval => (⟨p s,a.2.2.trans (Path.Homotopic.Quotient.mk
        (actualPathPrefix p s))⟩ : actualPathClassCover x0)) := by
    funext s
    obtain ⟨e,hpath⟩ := H.actualCoverOrbitLeg_prefix a.2.1 a.1 s
    exact (actualPrefix_sigma a.2.2 (actualPathPrefix p s)
      (H.actualCoverOrbitLeg a.2.1 ((s : ℝ)*a.1)) e.symm hpath).symm
  rw [he]
  exact h

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCoverOrbitEval_continuous
