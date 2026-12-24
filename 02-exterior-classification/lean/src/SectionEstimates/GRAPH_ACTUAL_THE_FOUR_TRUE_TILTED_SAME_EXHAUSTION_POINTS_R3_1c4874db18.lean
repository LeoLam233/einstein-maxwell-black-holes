import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TILTED_EXHAUSTION_HAS_A_C1_SUBSEQUENCE_FROM_ONLY_FOUR_TRUE_HOLDER_SLOTS
import TOD4_GRAPH_ACTUAL_TILTED_SAME_LAPSE_LIMIT
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

/-- Uniform convergence of a genuine written field on the
common compact chamber can be evaluated at the moving actual
points of the convergent exhaustion. -/
theorem actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
    {A : Type*} [TopologicalSpace A] (U : Set A) (z : ℕ→A) (z₀ : A)
    (zL : Tendsto z atTop (𝓝 z₀)) (zU : ∀ᶠ n in atTop,z n∈U)
    (a : ℕ→A→ℝ) (a₀ : A→ℝ) (c₀ : ContinuousAt a₀ z₀)
    (uniform : ∀ ε>0,∀ᶠ n in atTop,∀ y∈U,dist (a n y) (a₀ y)<ε) :
    Tendsto (fun n=>a n (z n)) atTop (𝓝 (a₀ z₀)) := by
  apply Metric.tendsto_nhds.2
  intro ε ε₀
  have e := half_pos ε₀
  have E := Metric.tendsto_nhds.1 (c₀.tendsto.comp zL) (ε/2) e
  filter_upwards [uniform (ε/2) e,zU,E] with n N U Y
  change dist (a₀ (z n)) (a₀ z₀)<ε/2 at Y
  exact (dist_triangle (a n (z n)) (a₀ (z n)) (a₀ z₀)).trans_lt
    (by linarith only [N (z n) U,Y])

set_option maxHeartbeats 4000000 in
/-- From the exact first four tilted slots, the original inverse
metric, and the same actual Killing field evaluated at the moving
height, converge to the actual signed physical lapse. Positive-lapse
approximants remain nonnegative in the limit, with no need to
divide by the lapse itself. -/
theorem actualGraph_same_written_C1_slope_and_moving_metric_limits_recover_the_true_signed_lapse_on_one_exhaustion_subsequence
    (S : Set SpaceModel) (Sc : IsCompact S) (O : Opens SpaceModel) (SO : S⊆O)
    (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (u : ℕ→SpaceModel→ℝ) (uC : ∀ n,ContDiffOn ℝ 1 (u n) O)
    (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n)))
    (G : ℕ→Cov2) (G₀ : Cov2) (T : ℕ→SpaceTimeModel→SpaceTimeModel) (T₀ : SpaceTimeModel→SpaceTimeModel)
    (K : Set SpaceTimeModel)
    (gC : ∀ a b,∀ z∈K,ContinuousAt (fun y=>G₀ y a b) z)
    (iC : ∀ a b,∀ z∈K,ContinuousAt (fun y=>(G₀ y)⁻¹ a b) z)
    (tC : ∀ a,∀ z∈K,ContinuousAt (fun y=>T₀ y a) z)
    (gU : ∀ a b,∀ ε>0,∀ᶠ n in atTop,∀ z∈K,dist (G n z a b) (G₀ z a b)<ε)
    (iU : ∀ a b,∀ ε>0,∀ᶠ n in atTop,∀ z∈K,dist ((G n z)⁻¹ a b) ((G₀ z)⁻¹ a b)<ε)
    (tU : ∀ a,∀ ε>0,∀ᶠ n in atTop,∀ z∈K,dist (T n z a) (T₀ z a)<ε)
    (Kc : IsClosed K) (pK : ∀ n,∀ x∈S,actualGraphTiltedRepackImmersion (u n) x∈K)
    (m : ℝ) (m₀ : 0<m) :
    let p (n : ℕ) (x : SpaceModel) : GraphSlopeField :=
      fun _ i=>chartDirectional (endUnitAxis i) (u n) x
    let z (n : ℕ) := actualGraphTiltedRepackImmersion (u n)
    let lapse (n : ℕ) (x : SpaceModel) :=
      -chartB (G n) (z n x) (stationaryGraphNormalCoord (G n) (p n x) (z n x)) (T n (z n x))
    (∀ n,∀ x∈S,m≤stationaryGraphPressure (G n) (p n x) (z n x))→
    (∀ n,∀ x∈S,0≤lapse n x)→
    ∃ (r : ℕ→ℕ) (v : actualGraphHolderSubmodule S α) (dv : Ix3→actualGraphHolderSubmodule S α),
      StrictMono r ∧
      (∀ x∈interior S,HasFDerivAt (actualFillingHolderWriteValue α v)
        (actualGraphDerivativeAssemble (fun y i=>actualFillingHolderWriteValue α (dv i) y) x) x) ∧
      ∀ x∈interior S,
        let w := actualFillingHolderWriteValue α v
        let a : GraphSlopeField := fun _ i=>actualFillingHolderWriteValue α (dv i) x
        let zx := actualGraphTiltedRepackImmersion w x
        let L := -chartB G₀ zx (stationaryGraphNormalCoord G₀ a zx) (T₀ zx)
        0≤L∧Tendsto (fun n=>lapse (r n) x) atTop (𝓝 L) := by
  intro p z lapse pm LP
  obtain ⟨r,v,dv,rr,uL,dL,vD⟩ :=
    actualGraph_the_same_four_original_tilted_holder_slots_extract_one_C1_limit_and_its_true_exhaustion_subsequence
      S Sc O SO α C α₀ C₀ u uC hu hD
  refine ⟨r,v,dv,rr,vD,?_⟩
  intro x X w a zx L
  let xS : S := ⟨x,interior_subset X⟩
  have wn : w x=v.val.1 xS := by
    change actualFillingHolderWriteValue α v x=_
    rw [actualFillingHolderWriteValue,dite_eq_left xS.property]
  have WL : Tendsto (fun n=>u (r n) x) atTop (𝓝 (w x)) := by rw [wn]; exact uL xS
  have zL : Tendsto (fun n=>z (r n) x) atTop (𝓝 zx) :=
    actualAxisRepack.symm.continuous.continuousAt.tendsto.comp (WL.prodMk_nhds tendsto_const_nhds)
  have zU : ∀ᶠ n in atTop,z (r n) x∈K := .of_forall (fun n=>pK (r n) x xS.property)
  have zxK : zx∈K := Kc.mem_of_tendsto zL zU
  have rT : Tendsto r atTop atTop := rr.tendsto_atTop
  have GG (i j : Ix4) : Tendsto (fun n=>G (r n) (z (r n) x) i j) atTop (𝓝 (G₀ zx i j)) :=
    actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      K (fun n=>z (r n) x) zx zL zU (fun n y=>G (r n) y i j) _ (gC i j zx zxK)
      (fun ε E=>rT.eventually (gU i j ε E))
  have II (i j : Ix4) : Tendsto (fun n=>(G (r n) (z (r n) x))⁻¹ i j) atTop (𝓝 ((G₀ zx)⁻¹ i j)) :=
    actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      K (fun n=>z (r n) x) zx zL zU (fun n y=>(G (r n) y)⁻¹ i j) _ (iC i j zx zxK)
      (fun ε E=>rT.eventually (iU i j ε E))
  have TT (i : Ix4) : Tendsto (fun n=>T (r n) (z (r n) x) i) atTop (𝓝 (T₀ zx i)) :=
    actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      K (fun n=>z (r n) x) zx zL zU (fun n y=>T (r n) y i) _ (tC i zx zxK)
      (fun ε E=>rT.eventually (tU i ε E))
  have JJ (i : Ix3) : Tendsto (fun n=>p (r n) x (z (r n) x) i) atTop (𝓝 (a zx i)) := by
    change Tendsto (fun n=>chartDirectional (endUnitAxis i) (u (r n)) x) atTop
      (𝓝 (actualFillingHolderWriteValue α (dv i) x))
    rw [actualFillingHolderWriteValue,dite_eq_left xS.property]
    exact dL i xS
  exact actualGraph_tilted_same_outer_height_lapse_limit_is_nonnegative
    (G∘r) G₀ (fun n=>z (r n) x) zx (fun n=>p (r n) x) a (fun n=>T (r n) (z (r n) x)) (T₀ zx)
    GG II JJ TT m m₀ (.of_forall (fun n=>pm (r n) x xS.property)) (.of_forall (fun n=>LP (r n) x xS.property))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
#print axioms EMClassification.Tod4.actualGraph_same_written_C1_slope_and_moving_metric_limits_recover_the_true_signed_lapse_on_one_exhaustion_subsequence
