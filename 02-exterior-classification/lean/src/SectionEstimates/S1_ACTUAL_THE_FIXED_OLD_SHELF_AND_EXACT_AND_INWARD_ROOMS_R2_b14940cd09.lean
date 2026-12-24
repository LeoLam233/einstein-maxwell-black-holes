import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_BASE_PAYS_ONE_COMPACT_CUTOFF_WITH_BOTH_ORIGINAL_CONSTANT_GERMS
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_REFINED_TRANSVERSE_PARTITION_HAS_GLOBALLY_COMPACT_CLOSED_ACTIVE_SUPPORTS

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]

/-- The cut of one exact old shelf determines the allowed receiving domain. -/
noncomputable def actualS1ExactOrInwardReceivingDomain (C Z S : Set Q) (q : Q) : Set Q := by
  classical
  exact C∩(if q∈S then Z else Sᶜ)

set_option maxHeartbeats 10500000 in
/-- Choose the geometrically fixed old shelf before choosing the actual
finite partition. There is a whole open neighborhood of the fixed
annulus where the cutoff is zero and every active donor is an exact
old donor. The other supported cells miss the closed shelf and are
free to select the genuine inward samples. The open receiving domain
can be prescribed inside the same true short-flow collar. -/
theorem actualS1_one_true_compact_gamma_shelf_and_one_cutoff_produce_one_exact_or_inward_supported_partition
    (K A B V C : Set Q)
    (KC : IsCompact K) (AC : IsCompact A) (BC : IsCompact B)
    (AK : A⊆K) (BA : Disjoint B A)
    (VO : IsOpen V) (AV : A⊆V) (CO : IsOpen C) (KK : K⊆C)
    (Paid : K→Set Q→Set Q→Prop)
    (get : ∀ (q : K) (O : Set Q),IsOpen O→q.val∈O→
      ∃ W : Set Q,IsOpen W∧q.val∈W∧W⊆O∧Paid q O W) :
    ∃ (χ : Q→ℝ) (I Z : Set Q),
      ContMDiff CutModel RModel ∞ χ∧tsupport χ⊆Aᶜ∧
      (∀ q,χ q∈Icc (0:ℝ) 1)∧
      IsOpen I∧B⊆I∧(∀ q∈I,χ q=1)∧
      IsOpen Z∧A⊆Z∧Z⊆V∧(∀ q∈Z,χ q=0)∧
      ∃ S : Set Q,IsCompact S∧A⊆interior S∧S⊆Z∧
        ∃ (J : Finset K) (N : Set Q) (θ : K→Q→ℝ) (U : K→Set Q),
          IsOpen N∧K⊆N∧N⊆C∧
          (∀ y∈N,(∀ i∈J,0≤θ i y)∧∑ i∈J,θ i y=1)∧
          (∀ i∈J,IsOpen (U i)∧i.val∈U i∧U i⊆C∧Paid i (actualS1ExactOrInwardReceivingDomain C Z S i.val) (U i)∧
            tsupport (θ i)⊆U i∧HasCompactSupport (θ i)∧ContMDiffOn CutModel RModel ∞ (θ i) N∧
            (i.val∈S→U i⊆Z)∧(i.val∉S→U i⊆Sᶜ))∧
          (∀ y∈S,∀ i∈J,y∈tsupport (θ i)→i.val∈S)∧
          A⊆N∩interior S := by
  classical
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace SpaceModel Q
  have AB : B⊆Aᶜ := fun x X Y=>Set.disjoint_left.mp BA X Y
  obtain ⟨χ,χs,supportχ,χrange,χone,_,_⟩ :=
    actualS1_the_same_native_base_has_a_smooth_cutoff_with_constant_germs_on_the_inner_core_and_the_unchanged_outside
      B Aᶜ BC AC.isClosed.isOpen_compl AB
  let I : Set Q := interior {x:Q|χ x=1}
  have BI : B⊆I := fun x X=>mem_interior_iff_mem_nhds.mpr (χone x X)
  let Z := V∩(tsupport χ)ᶜ
  have ZO : IsOpen Z := VO.inter (isClosed_tsupport χ).isOpen_compl
  have AZ : A⊆Z := fun x X=>⟨AV X,fun z=>supportχ z X⟩
  have flat : ∀ x∈Z,χ x=0 := fun x X=>notMem_support.mp (fun h=>X.2 (subset_closure h))
  obtain ⟨S,SC,_,AS,SZ⟩ := exists_compact_closed_between AC ZO AZ
  let O (q : K) : Set Q := actualS1ExactOrInwardReceivingDomain C Z S q.val
  have OP (q : K) : IsOpen (O q) := by
    change IsOpen (C∩(if q.val∈S then Z else Sᶜ))
    by_cases H : q.val∈S
    · exact CO.inter (by simp only [ite_eq_left H]; exact ZO)
    · exact CO.inter (by simp only [ite_eq_right H]; exact SC.isClosed.isOpen_compl)
  have qO (q : K) : q.val∈O q := by
    refine ⟨KK q.property,?_⟩
    by_cases H : q.val∈S
    · simpa only [ite_eq_left H] using SZ H
    · simpa only [ite_eq_right H] using (show q.val∈Sᶜ from H)
  choose U Uo Uc UO paid using (fun q : K=>get q (O q) (OP q) (qO q))
  obtain ⟨J,N,θ,No,KN,Pθ,mass⟩ :=
    actualS1_true_compact_transverse_base_constructs_one_finite_smooth_partition_of_compact_closed_supports
      K KC U Uo Uc
  let N' := N∩C
  have nar : ∀ q : K,U q⊆C := fun q x X=>(UO q X).1
  have yes (q : K) (X : q.val∈S) : U q⊆Z := by
    intro y Y
    have h : y∈(if q.val∈S then Z else Sᶜ) := (UO q Y).2
    rwa [ite_eq_left X] at h
  have no (q : K) (X : q.val∉S) : U q⊆Sᶜ := by
    intro y Y
    have h : y∈(if q.val∈S then Z else Sᶜ) := (UO q Y).2
    rwa [ite_eq_right X] at h
  have onI (x : Q) (X : x∈I) : χ x=1 :=
    interior_subset (s:={y:Q | χ y=1}) X
  refine ⟨χ,I,Z,χs,supportχ,χrange,isOpen_interior,BI,onI,
    ZO,AZ,inter_subset_left,flat,S,SC,AS,SZ,J,N',θ,U,No.inter CO,(fun x X=>⟨KN X,KK X⟩),
    inter_subset_right,(fun x X=>mass x X.1),?_,?_,?_⟩
  · intro i J'
    obtain ⟨smooth,supportθ,comp⟩ := Pθ i J'
    exact ⟨Uo i,Uc i,nar i,paid i,supportθ,comp,smooth.mono inter_subset_left,yes i,no i⟩
  · intro y Y i J' T
    by_contra N
    exact no i N ((Pθ i J').2.1 T) Y
  · exact fun x X=>⟨⟨KN (AK X),KK (AK X)⟩,AS X⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_true_compact_gamma_shelf_and_one_cutoff_produce_one_exact_or_inward_supported_partition
