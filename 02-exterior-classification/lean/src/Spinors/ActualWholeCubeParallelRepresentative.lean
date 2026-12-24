import integration_tod3.SpinActualClassicalToPhysicalWeakLimit
import integration_tod3.SpinActualLocalRepresentativeGlue

/-! Weakly parallel strong limits are smooth over the whole
actual open cube, not merely at the selected center. Local
representatives are representatives of the same L² limit,
and equality on overlaps is forced by the actual chart measure. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

theorem actual_one_cube_common_weak_parallel_representative
    {J : Type*} [Fintype J] (O : Opens CubePoint) (z : J→CubePoint→ℝ)
    (A : Fin 3→J→J→CubePoint→ℝ)
    (loc : ∀ x∈O,∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆O ∧
      ∃ q : J→CubePoint→ℝ,(∀ i,ContDiff ℝ ∞ (q i)) ∧
      (∀ i,q i=ᵐ[cubeLebesgue.restrict W] z i) ∧
      ∀ k i y,y∈W→chartDirectional (cubeCoordinate k) (q i) y=∑ j,A k i j y*q j y) :
    ∃ q : J→CubePoint→ℝ,(∀ i,ContDiffOn ℝ ∞ (q i) O) ∧
      (∀ i,q i=ᵐ[cubeLebesgue.restrict O] z i) ∧
      ∀ k i y,y∈O→chartDirectional (cubeCoordinate k) (q i) y=∑ j,A k i j y*q j y := by
  classical
  let _ : cubeLebesgue.IsOpenPosMeasure := by
    change (volume : Measure CubePoint).IsOpenPosMeasure
    infer_instance
  by_cases ne : (O : Set CubePoint).Nonempty
  · let _ : Nonempty O := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    choose W own sub f smooth ae par using fun x : O=>loc x.val x.property
    have eq (x y : O) (i : J) : EqOn (f x i) (f y i) ((W x : Set CubePoint)∩W y) := by
      have L : f x i=ᵐ[cubeLebesgue.restrict ((W x : Set CubePoint)∩W y)] z i :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae x i)
      have R : f y i=ᵐ[cubeLebesgue.restrict ((W x : Set CubePoint)∩W y)] z i :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae y i)
      exact MeasureTheory.Measure.eqOn_open_of_ae_eq (L.trans R.symm) ((W x).isOpen.inter (W y).isOpen)
        (smooth x i).continuous.continuousOn (smooth y i).continuous.continuousOn
    let F := fun i (y : CubePoint)=>if hy : y∈O then f ⟨y,hy⟩ i y else 0
    have same (x : O) (y : CubePoint) (hy : y∈W x) (i : J) : F i y=f x i y := by
      have hit := sub x hy
      change dite (y∈(O : Set CubePoint)) (fun h=>f ⟨y,h⟩ i y) (fun _=>0)=_
      rw [dite_eq_left hit]
      exact eq ⟨y,hit⟩ x i ⟨own ⟨y,hit⟩,hy⟩
    have smoothF (i : J) : ContDiffOn ℝ ∞ (F i) O := by
      intro y hy
      let x : O := ⟨y,hy⟩
      have T : F i=ᶠ[𝓝 y]f x i :=
        ((W x).isOpen.eventually_mem (own x)).mono (fun z hz=>same x z hz i)
      exact (((smooth x i).contDiffAt).congr_of_eventuallyEq T).contDiffWithinAt
    let V := fun x : O=>(Subtype.val : O→CubePoint) ⁻¹' (W x : Set CubePoint)
    have Vo (x : O) : IsOpen (V x) := (W x).isOpen.preimage continuous_subtype_val
    have cover : univ⊆⋃ x,V x := fun x _=>mem_iUnion.mpr ⟨x,own x⟩
    obtain ⟨s,ss⟩ := isLindelof_univ.indexed_countable_subcover V Vo cover
    have FA (i : J) : F i=ᵐ[cubeLebesgue.restrict O]z i := by
      have T (n : ℕ) : ∀ᵐ y ∂cubeLebesgue,y∈W (s n)→F i y=z i y := by
        refine (ae_restrict_iff' (W (s n)).isOpen.measurableSet).mp ?_
        filter_upwards [ae (s n) i,ae_restrict_mem (W (s n)).isOpen.measurableSet] with y h hy
        exact (same (s n) y hy i).trans h
      have Q : ∀ᵐ y ∂cubeLebesgue.restrict O,∀ n,y∈W (s n)→F i y=z i y :=
        ae_mono Measure.restrict_le_self (ae_all_iff.mpr T)
      filter_upwards [Q,ae_restrict_mem O.isOpen.measurableSet] with y hy yo
      obtain ⟨n,hn⟩ := mem_iUnion.mp (ss (mem_univ (⟨y,yo⟩ : O)))
      exact hy n hn
    refine ⟨F,smoothF,FA,?_⟩
    intro k i y hy
    let x : O := ⟨y,hy⟩
    have t (j : J) : F j=ᶠ[𝓝 y]f x j :=
      ((W x).isOpen.eventually_mem (own x)).mono (fun z hz=>same x z hz j)
    unfold chartDirectional
    rw [(t i).fderiv_eq]
    have P := par x k i y (own x)
    change fderiv ℝ (f x i) y (cubeCoordinate k)=∑ j,A k i j y*f x j y at P
    rw [P]
    exact Finset.sum_congr rfl (fun j _=>by rw [(t j).eq_of_nhds])
  · refine ⟨fun _ _=>0,fun _=>contDiffOn_const,?_ ,?_ ⟩
    · intro i
      filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
      exact (ne ⟨y,hy⟩).elim
    · intro k i y hy
      exact (ne ⟨y,hy⟩).elim

#print axioms actual_one_cube_common_weak_parallel_representative
end
end EMClassification.Tod3.SpinWeak
