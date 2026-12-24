import C30RSeatSpin.OriginalPhysicalOneRealAngularDiscCanBeAddedToTheSameNativeCompactContourArrangementR2

/-! Finite contour arrangement on one actual angular surface. The same
genuine chart discs cover after every radius refinement. All intersection
points stay on the original surface; there are only finite transverse
double crossings and no triple crossings. This produces a finite embedded
contour network, not yet a cellular decomposition of its complementary
planar faces. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

variable {X : Type*} [TopologicalSpace X]

def angularDiscReadsAlongNativeContour (A B : ActualOriginalNativeAngularDiscSeed X) (r : ℝ) (u : ℝ) : ℝ :=
  originalAngularDiscRadiusSq (A.chart A.center) (A.chart (B.realCircle r u))

def ActualOriginalAngularNativeCircleArrangement (P : Finset X)
    (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ) : Prop :=
  (∀ i∈P,r i∈Ioo (D i).inner (D i).limit) ∧
  (∀ i∈P,∀ j∈P,i≠j→((D i).actualContour (r i) ∩ (D j).actualContour (r j)).Finite) ∧
  (∀ i∈P,∀ j∈P,∀ k∈P,i≠j→i≠k→j≠k→
    ∀ x∈(D i).actualContour (r i),x∈(D j).actualContour (r j)→x∉(D k).actualContour (r k)) ∧
  ∀ i∈P,∀ j∈P,i≠j→
    ∀ u∈Icc (0:ℝ) (2*Real.pi),∀ v∈Icc (0:ℝ) (2*Real.pi),
      (D i).realCircle (r i) u=(D j).realCircle (r j) v →
      deriv (angularDiscReadsAlongNativeContour (D i) (D j) (r j)) v≠0 ∨
      deriv (angularDiscReadsAlongNativeContour (D j) (D i) (r i)) u≠0

theorem the_original_finite_native_angular_discs_admit_radii_with_a_finite_transverse_contour_network_and_no_triple_crossing
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X]
    (D : X→ActualOriginalNativeAngularDiscSeed X)
    (native : ∀i,(D i).chart=chartAt OriginalNativeAnglePlane (D i).center)
    (P : Finset X) :
    ∃ r,ActualOriginalAngularNativeCircleArrangement P D r := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _=>0,by simp [ActualOriginalAngularNativeCircleArrangement]⟩
  | @insert a V fresh ih =>
    obtain ⟨r,z⟩ := ih
    obtain ⟨rangeR,finiteOld,notTriple,transverseOld⟩ := z
    let I := ↥V
    let contour (i : X) := (D i).actualContour (r i)
    let pair (i j : I) : Set X := if i=j then ∅ else contour i.val∩contour j.val
    let W := ⋃ i:I,⋃ j:I,pair i j
    have pfin (i j : I) : (pair i j).Finite := by
      by_cases eq : i=j
      · simp [pair,eq]
      · have ne : i.val≠j.val := fun e=>eq (Subtype.ext e)
        simpa only [pair,if_neg eq,contour] using finiteOld i.val i.property j.val j.property ne
    have wfin : W.Finite := Set.finite_iUnion (fun i=>Set.finite_iUnion (pfin i))
    have overlap {i j x : X} (hi : i∈V) (hj : j∈V) (neq : i≠j)
        (li : x∈contour i) (lj : x∈contour j) : x∈W := by
      refine mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩⟩
      have ne : (⟨i,hi⟩ : I)≠⟨j,hj⟩ := fun e=>neq (congrArg Subtype.val e)
      simpa only [pair,if_neg ne] using (show x∈contour i ∩ contour j from ⟨li,lj⟩)
    obtain ⟨s,fit,miss,real⟩ :=
      one_actual_new_angular_chart_disc_can_be_chosen_to_meet_all_the_same_old_contours_transversely_and_no_existing_crossing
        (D a) (fun i : I=>D i.val) (fun i=>r i.val) (native a) (fun i=>native i.val)
        (fun i=>⟨(D i.val).inner_pos.trans (rangeR i.val i.property).1,(rangeR i.val i.property).2.le⟩)
        W wfin
    let R := Function.update r a s
    have atNew : R a=s := Function.update_self _ _ _
    have atOld (i : X) (hi : i∈V) : R i=r i :=
      Function.update_of_ne (by intro e; exact fresh (e ▸ hi)) _ _
    refine ⟨R,?_,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|base
      · rw [atNew]; exact fit
      · rw [atOld i base]; exact rangeR i base
    · intro i hi j hj neq
      rcases Finset.mem_insert.mp hi with rfl|hiV
      · have hjV : j∈V := (Finset.mem_insert.mp hj).resolve_left (Ne.symm neq)
        rw [atNew,atOld j hjV,inter_comm]
        exact (real ⟨j,hjV⟩).1
      · rcases Finset.mem_insert.mp hj with rfl|hjV
        · rw [atOld i hiV,atNew]
          exact (real ⟨i,hiV⟩).1
        · rw [atOld i hiV,atOld j hjV]
          exact finiteOld i hiV j hjV neq
    · intro i hi j hj k hk ij ik jk x xi xj xk
      rcases Finset.mem_insert.mp hi with rfl|hiV
      · have hjV := (Finset.mem_insert.mp hj).resolve_left (Ne.symm ij)
        have hkV := (Finset.mem_insert.mp hk).resolve_left (Ne.symm ik)
        rw [atNew] at xi
        rw [atOld j hjV] at xj
        rw [atOld k hkV] at xk
        exact Set.disjoint_left.mp miss xi (overlap hjV hkV jk xj xk)
      · rcases Finset.mem_insert.mp hj with rfl|hjV
        · have hkV := (Finset.mem_insert.mp hk).resolve_left (Ne.symm jk)
          rw [atNew] at xj
          rw [atOld i hiV] at xi
          rw [atOld k hkV] at xk
          exact Set.disjoint_left.mp miss xj (overlap hiV hkV ik xi xk)
        · rcases Finset.mem_insert.mp hk with rfl|hkV
          · rw [atNew] at xk
            rw [atOld i hiV] at xi
            rw [atOld j hjV] at xj
            exact Set.disjoint_left.mp miss xk (overlap hiV hjV ij xi xj)
          · rw [atOld i hiV] at xi
            rw [atOld j hjV] at xj
            rw [atOld k hkV] at xk
            exact notTriple i hiV j hjV k hkV ij ik jk x xi xj xk
    · intro i hi j hj neq
      rcases Finset.mem_insert.mp hi with rfl|hiV
      · have hjV := (Finset.mem_insert.mp hj).resolve_left (Ne.symm neq)
        rw [atNew,atOld j hjV]
        intro u hu v hv eq
        exact Or.inl ((real ⟨j,hjV⟩).2 v hv ⟨u,hu,eq⟩)
      · rcases Finset.mem_insert.mp hj with rfl|hjV
        · rw [atOld i hiV,atNew]
          intro u hu v hv eq
          exact Or.inr ((real ⟨i,hiV⟩).2 u hu ⟨v,hv,eq.symm⟩)
        · rw [atOld i hiV,atOld j hjV]
          exact transverseOld i hiV j hjV neq

theorem the_same_original_compact_angular_surface_has_a_finite_cover_of_native_discs_with_only_finite_transverse_double_contour_crossings
    [T2Space X] [CompactSpace X] [ChartedSpace OriginalNativeAnglePlane X]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ X] :
    ∃ (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ),
      (∀ i,(D i).center=i ∧ (D i).chart=chartAt OriginalNativeAnglePlane i) ∧
      (∀ x,∃ i∈P,x∈(D i).actualOpenDisc (r i)) ∧
      ActualOriginalAngularNativeCircleArrangement P D r := by
  obtain ⟨P,D,native,cover⟩ :=
    the_same_compact_angular_carrier_has_a_finite_cover_kept_by_every_admissible_choice_of_native_disc_radii (X:=X)
  obtain ⟨r,arr⟩ :=
    the_original_finite_native_angular_discs_admit_radii_with_a_finite_transverse_contour_network_and_no_triple_crossing
      D (fun i=>by rw [(native i).1]; exact (native i).2) P
  exact ⟨P,D,r,native,cover r (fun i hi=>⟨(arr.1 i hi).1.le,(arr.1 i hi).2.le⟩),arr⟩

#print axioms the_original_finite_native_angular_discs_admit_radii_with_a_finite_transverse_contour_network_and_no_triple_crossing
#print axioms the_same_original_compact_angular_surface_has_a_finite_cover_of_native_discs_with_only_finite_transverse_double_contour_crossings
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
