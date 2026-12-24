import integration_tod3.SpinActualLocalDualChargesGlueAlongEveryConnectedClosedCellOfTheTrueSimplyConnectedCap
import integration_tod3.SpinActualTheMinimalRealBarycentricStarsMeetExactlyTheirOwnClosedCofacesAndTheFaceGraphIsConnected

/-! A point in the real finite realization sees exactly the cells
containing its positive support. So the local dual sign step can be
checked combinatorially on that support's link. The descent then
works on the actual whole closed cells, not on a guessed nerve of a
cover by small balls. The same lemma applies to the spherical
links themselves, with their actual local edge and vertex links. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {J : Type*} [Fintype J] [DecidableEq J]

def actualSpinPhysicalClosedCell (K : Set (Finset J)) (s : Finset J) : Set (actualSpinBarycentricUnderlying K) :=
  Subtype.val ⁻¹' actualSpinClosedBarycentricSimplex s

def actualSpinNativeClosedCellBarycenter (K : Set (Finset J)) (s : Finset J) (h : s.Nonempty)
    (ks : s ∈ K) : actualSpinBarycentricUnderlying K :=
  ⟨actualSpinPhysicalFaceBarycenter s,s,ks,
    (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it s h).1⟩

theorem actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
    (K : Set (Finset J)) (s : Finset J) (ks : s ∈ K) (sne : s.Nonempty) :
    IsClosed (actualSpinPhysicalClosedCell K s) ∧ IsPreconnected (actualSpinPhysicalClosedCell K s) ∧
      actualSpinNativeClosedCellBarycenter K s sne ks ∈ actualSpinPhysicalClosedCell K s := by
  let S := actualSpinClosedBarycentricSimplex s
  let b := actualSpinPhysicalFaceBarycenter s
  have hB : b ∈ S := (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it s sne).1
  have se : S = ({x : J → ℝ | (∑ i, x i) = 1} ∩ (⋂ i : J, {x : J → ℝ | 0 ≤ x i})) ∩
      ⋂ i : {i : J // i ∉ s}, {x : J → ℝ | x i.val = 0} := by
    ext x
    change ((∀ i,0 ≤ x i) ∧ (∑ i,x i)=1 ∧ ∀ i,i∉s→x i=0) ↔ _
    constructor
    · rintro ⟨n,m,z⟩
      exact ⟨⟨m,mem_iInter.mpr n⟩,mem_iInter.mpr (fun i => z i.val i.property)⟩
    · rintro ⟨⟨m,n⟩,z⟩
      exact ⟨mem_iInter.mp n,m,fun i hi => mem_iInter.mp z ⟨i,hi⟩⟩
  have closed : IsClosed S := by
    rw [se]
    have w : IsClosed {x : J → ℝ | (∑ i,x i)=1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    have n : IsClosed (⋂ i : J, {x : J → ℝ | 0 ≤ x i}) :=
      isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have u : IsClosed (⋂ i : {i : J // i ∉ s}, {x : J → ℝ | x i.val = 0}) :=
      isClosed_iInter (fun i => isClosed_eq (continuous_apply i.val) continuous_const)
    exact (w.inter n).inter u
  have rays : StarConvex ℝ b S := by
    intro x hx a d ha hd mass
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hB.1 i)) (mul_nonneg hd (hx.1 i)),?_,?_⟩
    · change (∑ i, (a*b i+d*x i))=1
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hB.2.1,hx.2.1,mul_one,mul_one,mass]
    · intro i hi
      change a*b i+d*x i=0
      rw [hB.2.2 i hi,hx.2.2 i hi,mul_zero,mul_zero,zero_add]
  letI : ContractibleSpace S := rays.contractibleSpace ⟨b,hB⟩
  let incl : S → actualSpinBarycentricUnderlying K := fun x => ⟨x.val,s,ks,x.property⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  have rangeRead : range incl = actualSpinPhysicalClosedCell K s := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact v.property
    · intro h
      exact ⟨⟨x.val,h⟩,Subtype.ext rfl⟩
  refine ⟨closed.preimage continuous_subtype_val,?_,hB⟩
  rw [←rangeRead]
  exact isPreconnected_range hIncl

variable {T F E : Type*} [Fintype T] [Fintype F]

def actualSpinCombinatorialCofaceStep (tet : T → Finset J) (lo hi : F → T) (s : Finset J) (a b : T) : Prop :=
  s ⊆ tet a ∧ s ⊆ tet b ∧ ∃ f, (a=lo f ∧ b=hi f) ∨ (a=hi f ∧ b=lo f)

theorem actual_spin_the_same_finite_closed_realization_recovers_whole_native_cycle_exactness_from_its_genuine_combinatorial_links
    (K : Set (Finset J)) [LocallyPathConnectedSpace (actualSpinBarycentricUnderlying K)]
    [SimplyConnectedSpace (actualSpinBarycentricUnderlying K)]
    (base : actualSpinBarycentricUnderlying K)
    (tet : T → Finset J) (face : F → Finset J) (lo hi : F → T)
    (inTet : ∀ t, tet t ∈ K) (inFace : ∀ f, face f ∈ K)
    (tne : ∀ t, (tet t).Nonempty) (fne : ∀ f, (face f).Nonempty)
    (pure : ∀ s ∈ K, ∃ t, s ⊆ tet t)
    (low : ∀ f, face f ⊆ tet (lo f)) (high : ∀ f, face f ⊆ tet (hi f))
    (d₃ : (T → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2))
    (d₂ : (F → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2))
    (dd : ∀ z, d₂ (d₃ z) = 0) (row : ∀ z f, d₃ z f = z (lo f) + z (hi f))
    (links : ∀ s, s.Nonempty → (∃ r ∈ K, s ⊆ r) → ∀ t u, s ⊆ tet t → s ⊆ tet u →
      Relation.ReflTransGen (actualSpinCombinatorialCofaceStep tet lo hi s) t u)
    (integrate : ∀ z, d₂ z = 0 → ∀ s, s.Nonempty → (∃ r ∈ K, s ⊆ r) →
      ∃ q : T → ZMod 2, ∀ f, s ⊆ tet (lo f) → s ⊆ tet (hi f) → q (lo f) + q (hi f) = z f) :
    LinearMap.ker d₂ = LinearMap.range d₃ ∧
      ∀ φ : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2, (∀ z, φ (d₃ z) = 0) →
        ∃ β : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2, β.comp d₂ = φ := by
  let C := fun t => actualSpinPhysicalClosedCell K (tet t)
  let σ := fun (x : actualSpinBarycentricUnderlying K) => actualSpinRealPositiveSupport x.val
  have sample (x : actualSpinBarycentricUnderlying K) : ∃ r ∈ K, σ x ⊆ r := by
    obtain ⟨r,kr,hr⟩ := x.property
    exact ⟨r,kr,(actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x r).mpr hr⟩
  have read (x : actualSpinBarycentricUnderlying K) (t : T) : σ x ⊆ tet t ↔ x ∈ C t :=
    actual_spin_real_positive_support_reads_exactly_the_membership_of_each_closed_coface K x (tet t)
  have geom := fun t => actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
    K (tet t) (inTet t) (tne t)
  have all (x : actualSpinBarycentricUnderlying K) : ∃ t, x ∈ C t := by
    obtain ⟨r,kr,sr⟩ := sample x
    obtain ⟨t,ht⟩ := pure r kr
    exact ⟨t,(read x t).mp (sr.trans ht)⟩
  have conn (x : actualSpinBarycentricUnderlying K) (a b : T) (ha : x ∈ C a) (hb : x ∈ C b) :
      Relation.ReflTransGen (actualSpinIncidentTetStep C lo hi x) a b := by
    have g := links (σ x) (actual_spin_original_barycentric_minimum_support_is_nonempty K x) (sample x)
      a b ((read x a).mpr ha) ((read x b).mpr hb)
    induction g with
    | refl => exact .refl
    | tail _ h ih => exact (ih ((read x _).mp h.1)).tail ⟨(read x _).mp h.1,(read x _).mp h.2.1,h.2.2⟩
  let p := fun t => actualSpinNativeClosedCellBarycenter K (tet t) (tne t) (inTet t)
  let f := fun i => actualSpinNativeClosedCellBarycenter K (face i) (fne i) (inFace i)
  have shared (i : F) : f i ∈ C (lo i) ∩ C (hi i) := by
    have own := (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it (face i) (fne i)).1
    have lift (t : T) (h : face i ⊆ tet t) : f i ∈ C t := by
      change actualSpinPhysicalFaceBarycenter (face i) ∈ actualSpinClosedBarycentricSimplex (tet t)
      exact ⟨own.1,own.2.1,fun j hj => own.2.2 j (fun hf => hj (h hf))⟩
    exact ⟨lift (lo i) (low i),lift (hi i) (high i)⟩
  let U := actualSpinSmallPhysicalStarAt K
  have star (x : actualSpinBarycentricUnderlying K) :=
    actual_spin_the_small_native_star_at_one_barycentric_point_has_exactly_its_own_closed_coface_incidence K x
  apply actual_spin_the_closed_original_triangulated_three_body_has_no_mod_two_two_cycle_obstruction_after_its_own_local_link_checks
    base C (fun t => (geom t).1) all (fun t => (geom t).2.1) lo hi conn p
    (fun t => (geom t).2.2) f shared U (fun x => (star x).2.1) (fun x => (star x).1) d₃ d₂ dd row
  intro z hz i
  obtain ⟨q,rows⟩ := integrate z hz (σ i) (actual_spin_original_barycentric_minimum_support_is_nonempty K i) (sample i)
  refine ⟨q,?_⟩
  intro t v hv vlo vhi
  have a : i ∈ C (lo t) ∧ i ∈ C (hi t) :=
    ((star i).2.2 (tet (lo t)) (tet (hi t))).mp ⟨v,hv,vlo,vhi⟩
  exact rows t ((read i _).mpr a.1) ((read i _).mpr a.2)

#print axioms actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
#print axioms actual_spin_the_same_finite_closed_realization_recovers_whole_native_cycle_exactness_from_its_genuine_combinatorial_links
end
end EMClassification.Tod3.SpinObstruction