import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_FOUR_TILTED_SLOTS_PRODUCE_ONE_ACTUAL_C1_HEIGHT_WITH_CONVERGENT_FULL_PHYSICAL_JETS_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_LOCAL_NONLINEAR_WEAK_LAW_SURVIVES_THE_SAME_C1_EXHAUSTION_WITH_ITS_FULL_TIME_SOURCE_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_FOUR_TRUE_TILTED_LIMIT_SLOTS_READ_THE_ORIGINAL_PHYSICAL_LAPSE_ON_THE_SAME_EXHAUSTION_POINTS_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_C1_TILTED_LIMIT_OF_THE_SAME_PHYSICAL_WEAK_LAW_IS_SMOOTH_WITH_ITS_CLASSICAL_EQUATION_R4

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace MeasureTheory
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 6200000 in
/-- From a single real tilted exhaustion on a buffered native
compact set and its written maximal equations, extract one
common height and first jet. Pass the actual flux and full
time source along that very subsequence, then bootstrap its
limit to a smooth original graph with the correct equation.
The input assumes no independently smooth limiting graph. -/
theorem actualGraph_same_original_tilted_exhaustion_and_its_weak_equations_produce_one_smooth_limit_and_actual_jet
    (S : Set SpaceModel) (Sc : IsCompact S) (U : Opens SpaceModel) (SU : S⊆U)
    (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (u : ℕ→SpaceModel→ℝ) (uC : ∀ n,ContDiffOn ℝ 1 (u n) U)
    (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n)))
    (O K : Set ActualGraphFullJet) (Oo : IsOpen O) (Kc : IsClosed K) (KO : K⊆O)
    (J : ∀ n,MapsTo (actualGraphFullJetDisplay (u n)) (interior S) K)
    (F : ℕ→Ix3→ActualGraphFullJet→ℝ) (G : ℕ→ActualGraphFullJet→ℝ)
    (F₀ : Ix3→ActualGraphFullJet→ℝ) (G₀ : ActualGraphFullJet→ℝ)
    (fC : ∀ n j,ContinuousOn (F n j) K) (gC : ∀ n,ContinuousOn (G n) K)
    (fS : ∀ j,ContDiffOn ℝ ∞ (F₀ j) O) (gS : ContDiffOn ℝ ∞ G₀ O)
    (M : ℝ) (M₀ : 0≤M)
    (fB : ∀ n j x,x∈K→|F n j x|≤M) (gB : ∀ n x,x∈K→|G n x|≤M)
    (fL : ∀ j ε,0<ε→∀ᶠ n in atTop,∀ x∈K,dist (F n j x) (F₀ j x)<ε)
    (gL : ∀ ε,0<ε→∀ᶠ n in atTop,∀ x∈K,dist (G n x) (G₀ x)<ε)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ a∈O,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F₀ i) a (0,0,endUnitAxis j)*v j)*v i)
    (sym : ∀ a∈O,∀ i j,fderiv ℝ (F₀ i) a (0,0,endUnitAxis j)=fderiv ℝ (F₀ j) a (0,0,endUnitAxis i)) :
    let Ω : Opens SpaceModel := ⟨interior S,isOpen_interior⟩
    (∀ n,∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun x j=>F n j (actualGraphFullJetDisplay (u n) x))
        (fun x=>G n (actualGraphFullJetDisplay (u n) x)) φ x)=0) →
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ ∞ w Ω∧
      MapsTo (actualGraphFullJetDisplay w) Ω K∧
      ∀ x∈Ω,Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) x) atTop
        (𝓝 (actualGraphFullJetDisplay w x)) ∧
        actualGraphTiltedWrittenJetResidual F₀ G₀ (actualGraphFullJetDisplay w x)
          (graphCoreHessian w x)=0 := by
  intro Ω weak
  obtain ⟨r,w,rr,wC,Jlim⟩ :=
    actualGraph_same_tilted_four_slots_give_one_actual_C1_height_and_true_moving_jet_convergence
      S Sc U SU α C α₀ C₀ u uC hu hD
  let z (n : ℕ) := actualGraphFullJetDisplay (u (r n))
  let z₀ := actualGraphFullJetDisplay w
  have rc : Tendsto r atTop atTop := rr.tendsto_atTop
  have K₀ : MapsTo z₀ Ω K := fun x X=>Kc.mem_of_tendsto (Jlim x X)
    (.of_forall (fun n=>J (r n) X))
  have zC (n : ℕ) : ContinuousOn (z n) Ω :=
    (actualGraph_true_C1_continuous_display U (u (r n)) (uC (r n))).mono
      (interior_subset.trans SU)
  let A (n : ℕ) (x : SpaceModel) (j : Ix3) := F (r n) j (z n x)
  let B (n : ℕ) (x : SpaceModel) := G (r n) (z n x)
  let A₀ (x : SpaceModel) (j : Ix3) := F₀ j (z₀ x)
  let B₀ (x : SpaceModel) := G₀ (z₀ x)
  have am (n : ℕ) (j : Ix3) :
      AEStronglyMeasurable (fun x=>A n x j) ((volume : Measure SpaceModel).restrict Ω) :=
    ((fC (r n) j).comp (zC n) (J (r n))).aestronglyMeasurable Ω.isOpen.measurableSet
  have bm (n : ℕ) : AEStronglyMeasurable (B n) ((volume : Measure SpaceModel).restrict Ω) :=
    ((gC (r n)).comp (zC n) (J (r n))).aestronglyMeasurable Ω.isOpen.measurableSet
  have al (x : SpaceModel) (X : x∈Ω) (j : Ix3) :
      Tendsto (fun n=>A n x j) atTop (𝓝 (A₀ x j)) :=
    actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      K (fun n=>z n x) (z₀ x) (Jlim x X) (.of_forall (fun n=>J (r n) X)) (fun n=>F (r n) j) (F₀ j)
      ((fS j).continuousOn.continuousAt (Oo.mem_nhds (KO (K₀ X))))
      (fun ε E=>rc.eventually (fL j ε E))
  have bl (x : SpaceModel) (X : x∈Ω) : Tendsto (fun n=>B n x) atTop (𝓝 (B₀ x)) :=
    actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      K (fun n=>z n x) (z₀ x) (Jlim x X) (.of_forall (fun n=>J (r n) X)) (fun n=>G (r n)) G₀
      (gS.continuousOn.continuousAt (Oo.mem_nhds (KO (K₀ X)))) (fun ε E=>rc.eventually (gL ε E))
  have law := actualGraph_same_local_weak_equation_survives_the_true_exhaustion_flux_and_time_source_limit
    Ω M M₀ A B A₀ B₀ am bm (fun n x X j=>fB (r n) j _ (J (r n) X))
    (fun n x X=>gB (r n) _ (J (r n) X)) al bl (fun n=>weak (r n))
  obtain ⟨normal,Q⟩ := actualGraph_same_admissible_C1_weak_tilted_limit_is_smooth_and_keeps_the_actual_classical_equation
    Ω O Oo w wC F₀ G₀ fS gS (fun _ X=>KO (K₀ X)) ell ell₀ E sym law
  exact ⟨r,w,rr,normal,K₀,fun x X=>⟨Jlim x X,Q x X⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_original_tilted_exhaustion_and_its_weak_equations_produce_one_smooth_limit_and_actual_jet
