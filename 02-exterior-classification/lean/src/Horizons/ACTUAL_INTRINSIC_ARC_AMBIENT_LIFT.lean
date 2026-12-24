import TOD6_HORIZON_ACTUAL_PROJECTED_GRAPH_SPRAY_R2

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A solution of the actual intrinsic sheet spray lifts to a genuine
ambient geodesic arc on the full supplied closed interval. -/
theorem horizon_actual_graph_intrinsic_arc_lifts
    (G : Cov2) (O : Set SpaceTimeModel) (b : SpaceModel → ℝ)
    (q : ℝ → SpaceModel × SpaceModel) {a c : ℝ} :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let F := fun t => (X (q t).1,fderiv ℝ X (q t).1 (q t).2)
    (∀ t ∈ Icc a c, X (q t).1 ∈ O) →
    (∀ t ∈ Icc a c, ContDiffAt ℝ (1+1) b (q t).1) →
    (∀ t ∈ Icc a c, fderiv ℝ (horizonActualGraphDefining b) (X (q t).1)
      (immersionSecond G X (q t).1 (q t).2 (q t).2) = 0) →
    (∀ t ∈ Icc a c, HasDerivAt q (horizonActualProjectedGraphSpray G b (q t)) t) →
    TrueGeodesicArc G O F (Icc a c) := by
  dsimp only
  intro hO hb hTan hq
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let F := fun t => (X (q t).1,fderiv ℝ X (q t).1 (q t).2)
  intro t ht
  refine ⟨hO t ht,?_⟩
  have hp := hq t ht
  rw [horizon_actual_projected_graph_spray_eq G b (q t)] at hp
  obtain ⟨hPos,hVel⟩ := horizon_actual_projected_geodesic_ambient_acceleration
    G b (fun s => (q s).1) (fun s => (q s).2) t (hb t ht) hp.fst
    (hTan t ht) hp.snd
  have h := hPos.prodMk hVel
  change HasDerivAt F ((F t).2,-chartGamma G (F t).1 (F t).2 (F t).2) t at h
  have hSpray : ((F t).2,-chartGamma G (F t).1 (F t).2 (F t).2) = geodesicField G (F t) := by
    apply Prod.ext
    · rfl
    · exact (chartGamma_geodesic G (F t).1 (F t).2).symm
  rwa [hSpray] at h

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_intrinsic_arc_lifts