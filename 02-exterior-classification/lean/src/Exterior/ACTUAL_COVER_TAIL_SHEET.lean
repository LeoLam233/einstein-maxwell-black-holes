import DOC_ACTUAL_COVER_RADIAL_TAIL
import DOC_ACTUAL_LIFTED_SHEET_TOPOLOGY
import DOC_ACTUAL_PATHCLASS_COVER_T2
import CAUSAL_ACTUAL_COVER_TUBE_BARRIER

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) {R : ℝ}

def tailRun (z : ℝ × H.FarLabel) : H.outside := H.actualCoverOrbitClock (H.tailPoint z.2) z.1

theorem tailRun_val (z : ℝ × H.FarLabel) :
    (H.tailRun z).val = H.flow.eval z.1 (H.selectedEnd.ι z.2.val) :=
  congrArg (H.flow.eval z.1) (H.actualTailCut_val z.2)

theorem tailRun_embedding : Topology.IsOpenEmbedding H.tailRun := by
  obtain ⟨e,he⟩ := H.actualOpenTailTube_product
  have hre : H.tailRun = Subtype.val ∘ e :=
    funext fun a => Subtype.ext ((H.tailRun_val a).trans (he a).symm)
  rw [hre]
  exact H.actualOpenTailTube_isOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

def closedTube (R : ℝ) : Set H.outside :=
  H.tailRun '' {z : ℝ × H.FarLabel | R ≤ ‖z.2.val‖}

theorem closedTube_eventually :
    ∃ R₀ : ℝ, H.R < R₀ ∧ ∀ R ≥ R₀, IsClosed (H.closedTube R) := by
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  obtain ⟨R₁,hR₁,hT⟩ := H.actualAFClosedTails_andStationaryTubes x hx
  refine ⟨R₁ + 1,hR₁.trans_lt (lt_add_one _),?_⟩
  intro R hR
  have hR' := (lt_add_one R₁).le.trans hR
  have hr : H.R < R := (hR₁.trans_lt (lt_add_one R₁)).trans_le hR
  let T := H.selectedEnd.cutChart '' {u : SpaceModel | R ≤ ‖u‖}
  let A : Set H.outside := Subtype.val ⁻¹' (H.cut.inclusion '' T)
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  have he : H.closedTube R = {z : H.outside | ∃ t : ℝ, ∃ y ∈ A, φ t y = z} := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨a.1,H.tailPoint a.2,?_,rfl⟩
      refine ⟨H.selectedEnd.cutChart a.2.val,⟨a.2.val,ha,rfl⟩,?_⟩
      exact (H.selectedEnd.sameCut (H.beyond_original_radius.trans a.2.property)).symm.trans
        (H.actualTailCut_val a.2).symm
    · rintro ⟨t,y,⟨s,⟨u,hu,hus⟩,hsy⟩,rfl⟩
      have huR : H.R < ‖u‖ := hr.trans_le hu
      let f : H.FarLabel := ⟨u,huR⟩
      have hfy : H.tailPoint f = y := Subtype.ext ((H.actualTailCut_val f).trans
        ((H.selectedEnd.sameCut (H.beyond_original_radius.trans huR)).trans
          ((congrArg H.cut.inclusion hus).trans hsy)))
      exact ⟨(t,f),hu,congrArg (φ t) hfy⟩
  rw [he]
  exact (hT R hR').2.2

/-- A full stationary lift with fixed prescribed sphere. The
projection equals the original open embedding on all real times. -/
structure TailSheet (hR : H.R < R) (L : ActualEndUnitSphere → actualPathClassCover x0) where
  eval : ℝ × H.FarLabel → actualPathClassCover x0
  cont : Continuous eval
  proj : actualPathClassProjection x0 ∘ eval = H.tailRun
  boundary : ∀ t a, eval (t,H.sphereLabel hR a) = H.actualCoverOrbitEval x0 t (L a)

theorem tailSheet_exists (hR : H.R < R) (L : ActualEndUnitSphere → actualPathClassCover x0)
    (hl : Continuous L) (he : actualPathClassProjection x0 ∘ L = H.actualSphereChart hR) :
    Nonempty (H.TailSheet x0 hR L) := by
  obtain ⟨G,hG,hproj,hb⟩ := H.actualTailLift x0 hR L hl he
  let F := fun z : ℝ × H.FarLabel => H.actualCoverOrbitEval x0 z.1 (G z.2)
  have hc : Continuous F := (H.actualCoverOrbitEval_continuous x0).comp
    (continuous_fst.prodMk (hG.comp continuous_snd))
  refine ⟨⟨F,hc,?_,?_⟩⟩
  · funext z
    exact (H.actualCoverOrbitEval_projection x0 z.1 (G z.2)).trans
      (congrArg (fun y => H.actualCoverOrbitClock y z.1) (hproj z.2))
  · intro t a
    exact congrArg (H.actualCoverOrbitEval x0 t) (hb a)

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.tailRun_val
#print axioms EMClassification.ClassificationInput.tailRun_embedding
#print axioms EMClassification.ClassificationInput.closedTube_eventually
#print axioms EMClassification.ClassificationInput.tailSheet_exists
