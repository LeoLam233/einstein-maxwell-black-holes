import integration_tod3.SpinActualOnlyTheOldPhysicalChartOnEachCappedOverlapProducesTheOriginalSmoothSpinPrelift
import integration_tod3.SpinActualAFineCappedMeshRestrictsTheOriginalMetricToItsExactOldStarsR2
import integration_tod3.SpinActualTheCappedNerveKeepsEveryPhysicalDefectTheSameAndTheClosedCellPrimitiveCorrectsAllOriginalSpinTransitions
import integration_tod3.SpinActualTriangulatedNativeOrbitChartsHaveGenuineSimplyConnectedWrittenOverlaps

/-! Ordinary stars and their intersections keep their true topology
unless they meet a new endpoint. When that occurs every star in the
intersection uses one and the same old room. On those overlaps the
true spin rotation has the identity lift and its defect vanishes.
This statement produces one smooth lift before choosing any face
values; the subsequently sampled defects cannot depend on points. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9200000

variable {M B J I P : Type*} [TopologicalSpace M] [TopologicalSpace B]
  [Fintype J] [DecidableEq J]

theorem actual_spin_the_real_filled_star_cover_produces_one_physical_prelift_and_its_defects_are_constant_on_all_original_common_stars
    (old : M → B) (oldEmbedding : IsOpenEmbedding old) (center : I → B)
    (punctured : (range old)ᶜ = range center)
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K)
    (mark : J → P ⊕ I)
    (nearCenter : ∀ j i, center i ∈ actualSpinPhysicalOpenStar K e {j} → mark j = .inr i)
    (A C : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo C)
    (room : P ⊕ I → M) (owner : J → M) (sel : M → J) (fixed : ∀ j, sel (owner j) = j)
    (star : ∀ p, (C.chart p).source = old ⁻¹' actualSpinPhysicalOpenStar K e {sel p})
    (coord : ∀ p, (C.chart p : M → SpaceModel) = A.chart (room (mark (sel p))))
    (unit : ∀ p y, y ∈ (C.chart p).target → o.sign p y * o.sign p y = 1)
    (sym : ∀ p y, y ∈ (C.chart p).target → ∀ i j, C.metric p y i j = C.metric p y j i)
    (pos : ∀ p y, y ∈ (C.chart p).target → ∀ v : Tangent, v ≠ 0 → 0 < spinPhysicalQuadratic (C.metric p y) v)
    (diff : ∀ p q, ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) :
    ∃ F : ActualC30RMarkedSpinPrelift C,
      (∀ p y, F.coframe p y = actualPhysicalOrientedSpinCoframe (o.sign p y) (C.metric p y)) ∧
      (∀ p q i, mark (sel p) = .inr i → mark (sel q) = .inr i →
        ∀ x, F.lift p q x = actualSpinQOne) ∧
      ∀ a b c x y, x ∈ (C.chart (owner a)).source → x ∈ (C.chart (owner b)).source → x ∈ (C.chart (owner c)).source →
        y ∈ (C.chart (owner a)).source → y ∈ (C.chart (owner b)).source → y ∈ (C.chart (owner c)).source →
        F.defect (owner a) (owner b) (owner c) x = F.defect (owner a) (owner b) (owner c) y := by
  classical
  let polar : M → M → Prop := fun p q => ∃ i, mark (sel p) = .inr i ∧ mark (sel q) = .inr i
  have same (p q : M) (pair : polar p q) (x : M) (_ : x ∈ (C.chart p).source) (_ : x ∈ (C.chart q).source) :
      C.chart p =ᶠ[𝓝 x] C.chart q := by
    obtain ⟨i,hp,hq⟩ := pair
    change (C.chart p : M → SpaceModel) =ᶠ[𝓝 x] (C.chart q : M → SpaceModel)
    filter_upwards [] with z
    have readEq : (A.chart (room (mark (sel p))) : M → SpaceModel) = A.chart (room (mark (sel q))) := by
      rw [hp,hq]
    exact congrFun ((coord p).trans (readEq.trans (coord q).symm)) z
  have good (p q : M) (notPolar : ¬ polar p q) (ne : Nonempty (C.spinOverlap p q)) :
      SimplyConnectedSpace (C.spinOverlap p q) := by
    let I₀ := (C.chart p).source ∩ (C.chart q).source
    let t : Finset J := {sel p,sel q}
    let U := actualSpinPhysicalOpenStar K e t
    have exactPair : I₀ = old ⁻¹' U := by
      dsimp only [I₀,U]
      rw [star p,star q]
      ext x
      simp [actualSpinPhysicalOpenStar,t]
    let cart := actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection C p q
    obtain ⟨v⟩ := ne
    have hz : (cart v).val ∈ I₀ := (cart v).property
    have hu : old (cart v).val ∈ U := by rw [exactPair] at hz; exact hz
    obtain ⟨_,h⟩ := actual_spin_the_filled_common_star_either_is_an_exact_restriction_of_the_original_open_embedding_or_has_one_shared_physical_polar_room
      old oldEmbedding center punctured K e mark nearCenter t (Finset.insert_nonempty ..) ⟨_,hu⟩
    rcases h with ⟨_,_,ct,_⟩ | ⟨i,_,hm⟩
    · letI : ContractibleSpace I₀ := exactPair.symm ▸ ct
      letI : ContractibleSpace (C.spinOverlap p q) := cart.contractibleSpace
      infer_instance
    · exact (notPolar ⟨i,hm _ (by simp [t]),hm _ (by simp [t])⟩).elim
  obtain ⟨F,frame,one⟩ := C.actual_the_native_signed_prelift_uses_constant_one_on_coinciding_polar_rooms_and_only_real_lifts_elsewhere
    o unit sym pos diff polar same good
  refine ⟨F,frame,(fun p q i hp hq => one p q ⟨i,hp,hq⟩),?_⟩
  let cap : J → Option I := Sum.elim (fun _ => none) some ∘ mark
  have comparable (a b : J) (i : I) (ha : cap a = some i) (hb : cap b = some i) (x : M) :
      F.lift (owner a) (owner b) x = actualSpinQOne := by
    have h (j : J) (hj : cap j = some i) : mark j = .inr i := by
      rcases w : mark j with p | k
      · simp [cap,w] at hj
      · simpa [cap,w] using hj
    exact one (owner a) (owner b) ⟨i,by rw [fixed]; exact h a ha,by rw [fixed]; exact h b hb⟩ x
  apply actual_spin_the_original_capped_nerve_defect_is_constant_in_each_true_intersection_without_any_metric_on_the_new_centers
    F owner cap diff comparable
  intro a b c
  let I₀ := (C.chart (owner a)).source ∩ ((C.chart (owner b)).source ∩ (C.chart (owner c)).source)
  let t : Finset J := {a,b,c}
  let U := actualSpinPhysicalOpenStar K e t
  have exactTriple : I₀ = old ⁻¹' U := by
    dsimp only [I₀,U]
    rw [star (owner a),star (owner b),star (owner c),fixed a,fixed b,fixed c]
    ext x
    simp [actualSpinPhysicalOpenStar,t]
  change IsPreconnected I₀ ∨ ∃ i, cap a = some i ∧ cap b = some i ∧ cap c = some i
  by_cases h : I₀.Nonempty
  · obtain ⟨v,hv⟩ := h
    have hu : old v ∈ U := by rw [exactTriple] at hv; exact hv
    obtain ⟨_,h⟩ := actual_spin_the_filled_common_star_either_is_an_exact_restriction_of_the_original_open_embedding_or_has_one_shared_physical_polar_room
      old oldEmbedding center punctured K e mark nearCenter t (Finset.insert_nonempty ..) ⟨_,hu⟩
    rcases h with ⟨_,_,ct,_⟩ | ⟨i,_,hm⟩
    · left
      letI : ContractibleSpace I₀ := exactTriple.symm ▸ ct
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    · right
      have r (j : J) (hj : j ∈ t) : cap j = some i := by simp [cap,hm j hj]
      exact ⟨i,r a (by simp [t]),r b (by simp [t]),r c (by simp [t])⟩
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

#print axioms actual_spin_the_real_filled_star_cover_produces_one_physical_prelift_and_its_defects_are_constant_on_all_original_common_stars
end
end EMClassification.Tod3.SpinObstruction