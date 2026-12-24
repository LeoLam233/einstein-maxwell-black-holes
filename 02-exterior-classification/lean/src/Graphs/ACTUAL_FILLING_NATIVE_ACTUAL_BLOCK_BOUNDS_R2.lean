import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_MATRIX_PRICE_R2

/-! Use one finite chart family from the original square partition
to choose the native global measured block bounds. The active
regions are actual compact chart buffers; no solution-dependent
elliptic constant or inactive constraint is introduced. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open scoped Topology BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [T2Space B] [Fintype ι] [Nonempty ι]

theorem actualFilling_same_compact_matrix_family_native_block_prices
    (S : ι→Set B) (Sc : ∀ k,IsCompact (S k))
    (a : B→ι→Matrix Ix3 Ix3 ℝ)
    (aC : ∀ k i j,ContinuousOn (fun x=>a x k i j) (S k))
    (pos : ∀ x k,x∈S k→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,a x k i j*v j*v i)) :
    ∃ κ>0,∃ M≥κ,∃ A : B→ι→Matrix Ix3 Ix3 ℝ,
      (∀ k i j,Measurable (fun x=>A x k i j)) ∧
      (∀ x k,x∈S k→A x k=a x k) ∧
      (∀ x k,x∈S k→∀ i j,|A x k i j|≤M) ∧
      ∀ x k,x∈S k→∀ v : Ix3→ℝ,
        κ*(∑ i,(v i)^2)≤∑ i,∑ j,A x k i j*v j*v i := by
  classical
  have W (k : ι) := actualFilling_same_compact_buffer_uniform_ellipticity (S k) (Sc k)
    (fun x=>a x k) (aC k) (fun x hx=>pos x k hx)
  choose c c₀ K cK H E using W
  let κ := (Finset.univ : Finset ι).inf' Finset.univ_nonempty c
  have κ₀ : 0<κ := (Finset.lt_inf'_iff _).2 (fun k _=>c₀ k)
  have b (k : ι) : κ≤c k := Finset.inf'_le _ (Finset.mem_univ k)
  let M := κ+∑ k : ι,K k
  have K₀ (k : ι) : 0≤K k := (c₀ k).le.trans (cK k)
  have m (k : ι) : K k≤M :=
    (Finset.single_le_sum (fun k _=>K₀ k) (Finset.mem_univ k)).trans (by dsimp [M];linarith only [κ₀])
  let A := fun x k=>(S k).piecewise (fun x=>a x k) (fun _=>0) x
  have V (x : B) (k : ι) (hx : x∈S k) : A x k=a x k :=
    piecewise_eq_of_mem _ _ _ hx
  have AQ (k : ι) (i j : Ix3) : Measurable (fun x=>A x k i j) := by
    have R : (fun x=>A x k i j)=(S k).piecewise (fun x=>a x k i j) (fun _=>0) := by
      funext x
      by_cases hx : x∈S k <;> simp [A,hx]
    rw [R]
    exact (aC k i j).measurable_piecewise continuous_const.continuousOn (Sc k).isClosed.measurableSet
  refine ⟨κ,κ₀,M,le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>K₀ k)),A,AQ,V,?_,?_⟩
  · intro x k hx i j
    rw [V x k hx]
    exact (H k x hx i j).trans (m k)
  · intro x k hx v
    let w : SpaceModel := WithLp.toLp 2 v
    have L := E k x hx w
    have B : κ*‖w‖^2≤c k*‖w‖^2 := mul_le_mul_of_nonneg_right (b k) (sq_nonneg _)
    rw [V x k hx]
    have n : ‖w‖^2=∑ i : Ix3,(v i)^2 := EuclideanSpace.real_norm_sq_eq w
    rw [←n]
    exact B.trans L

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_compact_matrix_family_native_block_prices
