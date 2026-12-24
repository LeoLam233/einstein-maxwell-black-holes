import C30RSeatEndsPositiveOrigin
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- A true angular return on the physical cut forces its own bifurcate origin
to be fixed, and forces a positive exponent there in the signed forward time.
Neither a stationary fixed origin nor its boost is an input. -/
theorem an_angular_period_at_an_ordinary_R20_label_forces_its_actual_bifurcation_origin_to_return_with_positive_physical_exponent
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    let E:=edgeOf R.sectionSet
    ∃(k:E→Bool×(M×SpaceTimeModel))(P:ℝ→E→E), H.IntrinsicMixedFiniteSectionMark E k ∧
      Continuous (fun x:ℝ×E=>P x.1 x.2) ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      ∀x:E,x.val.point∉H.HplusClosed∩H.HminusClosed→∀o,H.OriginalSignedCutRayOrigin (k x).1 (k x).2 o →
        let b:=(k x).1
        ∃(A:H.ActualDoubleAxisMark o)(r d:ℝ),0<r ∧ r∈H.originalCenteredAffineDomain (A.phase b) ∧ 0<d ∧
        H.originalCenteredAffinePhase (A.phase b) r=phaseScale d (k x).2 ∧
        ∀T:ℝ,0<T→ P T x=x →
          let t:=if b then T else -T
          H.actualSeparatedStationaryHomeomorph t o=o ∧ ∃a:ℝ,1<a ∧ 0<Real.log a/T ∧
            H.stationaryPhase t (A.phase b)=phaseScale a (A.phase b) := by
  intro E
  obtain ⟨k,P,mk,con,idP,g,inv,_,_,transport⟩:=H.the_whole_actual_R20_mixed_edge_has_one_jointly_continuous_all_time_stationary_action_and_exact_original_ray_origins R
  refine ⟨k,P,mk,con,idP,g,?_⟩
  intro x nd o oo b
  obtain ⟨A,r,d,rp,hr,dp,hit,returning⟩:=every_positive_stationary_return_at_an_actual_double_origin_carrying_an_ordinary_R20_label_has_strictly_positive_physical_boost_exponent R mk x nd o oo
  refine ⟨A,r,d,rp,hr,dp,hit,?_⟩
  intro T Tp fixed t
  have it:P (-T) x=x:=by simpa only [fixed] using (inv T x).1
  have atT:P t x=x:=by dsimp only [t];split <;> assumption
  have move:=transport t x o oo
  rw [atT] at move
  have same: H.actualSeparatedStationaryHomeomorph t o=o:=(H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time).1 _ _ _ _ move oo
  exact ⟨same,returning T Tp same⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_angular_period_at_an_ordinary_R20_label_forces_its_actual_bifurcation_origin_to_return_with_positive_physical_exponent
