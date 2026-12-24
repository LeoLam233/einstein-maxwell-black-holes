import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite genuine smooth collar partitions on the actual spatial
test manifold, including a model with boundary. In contrast to a
pointwise partition alone, the sum is identically one on an open
neighborhood of the compact tested set, so its derivative vanishes
there and the true weak Stokes cutoff errors cancel. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {E S M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace S] [TopologicalSpace M] [ChartedSpace S M]
  (I : ModelWithCorners ℝ E S)

theorem actual_smooth_partition_from_spatial_cutoffs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι→M→ℝ)
    (hb : ∀ j,ContMDiff I 𝓘(ℝ) ∞ (b j) ∧ HasCompactSupport (b j) ∧
      ∀ x,b j x∈Icc (0:ℝ) 1) :
    ∃ w : ι→M→ℝ,
      (∀ j∈s,ContMDiff I 𝓘(ℝ) ∞ (w j) ∧ HasCompactSupport (w j) ∧
        tsupport (w j)⊆tsupport (b j) ∧ ∀ x,0≤w j x) ∧
      ∀ x,(∑ j∈s,w j x)=1-∏ j∈s,(1-b j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _=>0,?_,?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨w,hw,hs⟩ := ih
    let W : ι→M→ℝ := fun j x=>if j=i then b i x else (1-b i x)*w j x
    have hWi : W i=b i := by funext x; simp [W]
    have hWj (j : ι) (hji : j≠i) : W j=fun x=>(1-b i x)*w j x := by
      funext x
      simp only [W,ite_eq_right hji]
    refine ⟨W,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hWi]
        exact ⟨(hb j).1,(hb j).2.1,Subset.rfl,fun x=>((hb j).2.2 x).1⟩
      · have hji : j≠i := fun h=>hi (h ▸ hj)
        have hj' := hw j hj
        have hMul : tsupport (W j)⊆tsupport (w j) := by
          apply closure_mono
          intro x hx z
          apply hx
          change w j x=0 at z
          rw [hWj j hji]
          change (1-b i x)*w j x=0
          rw [z,mul_zero]
        refine ⟨?_,hj'.2.1.of_isClosed_subset isClosed_closure hMul,hMul.trans hj'.2.2.1,?_⟩
        · rw [hWj j hji]
          exact (contMDiff_const.sub (hb i).1).mul hj'.1
        · intro x
          rw [hWj j hji]
          exact mul_nonneg (sub_nonneg.mpr ((hb i).2.2 x).2) (hj'.2.2.2 x)
    · intro x
      rw [Finset.sum_insert hi,Finset.prod_insert hi,hWi]
      have hSum : (∑ j∈s,W j x)=(1-b i x)*∑ j∈s,w j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hWj j (fun h=>hi (h ▸ hj))]
      rw [hSum,hs]
      ring

theorem actual_spatial_smooth_cutoff_inside
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    {O : Set M} (hO : IsOpen O) {p : M} (hp : p∈O) :
    ∃ f : M→ℝ,ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆O ∧
      (∀ᶠ x in 𝓝 p,f x=1) ∧ ∀ x,f x∈Icc (0:ℝ) 1 := by
  obtain ⟨K,hK,hpk,hKO⟩ := exists_compact_subset hO hp
  have hsub : ({p} : Set M)⊆interior K := singleton_subset_iff.mpr hpk
  obtain ⟨f,hf,hzero,hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n:=(⊤ : ENat)) isClosed_singleton hsub
  have hsup : support (f : M→ℝ)⊆K := by
    intro x hx
    by_contra z
    exact hx (hzero x z)
  have ht : tsupport (f : M→ℝ)⊆K := closure_minimal hsup hK.isClosed
  exact ⟨f,f.contMDiff,hK.of_isClosed_subset isClosed_closure ht,ht.trans hKO,
    by simpa using hf,hrange⟩

theorem actual_spatial_collar_compact_neighborhood_partition
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    {C : Set M} (hC : IsCompact C)
    (O : C→Set M) (hO : ∀ p,IsOpen (O p)) (hp : ∀ p,p.val∈O p) :
    ∃ (w : C→M→ℝ) (N : Finset C),
      (∀ p∈N,ContMDiff I 𝓘(ℝ) ∞ (w p) ∧ HasCompactSupport (w p) ∧
        tsupport (w p)⊆O p ∧ ∀ x,0≤w p x) ∧
      ∀ x∈C, (fun y=>∑ p∈N,w p y)=ᶠ[𝓝 x] (fun _=>(1:ℝ)) := by
  classical
  choose b hb hc hs ho hr using fun p=>actual_spatial_smooth_cutoff_inside I (hO p) (hp p)
  let U := fun p : C=>interior {x | b p x=1}
  have hU (p : C) : p.val∈U p := mem_interior_iff_mem_nhds.mpr (ho p)
  obtain ⟨N,hN⟩ := hC.elim_finite_subcover U (fun _=>isOpen_interior)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hU ⟨x,hx⟩⟩)
  obtain ⟨w,hw,sum⟩ := actual_smooth_partition_from_spatial_cutoffs I N b
    (fun p=>⟨hb p,hc p,hr p⟩)
  refine ⟨w,N,fun p pN=>⟨(hw p pN).1,(hw p pN).2.1,(hw p pN).2.2.1.trans (hs p),
    (hw p pN).2.2.2⟩,?_⟩
  intro x hx
  obtain ⟨p,yy⟩ := mem_iUnion.mp (hN hx)
  obtain ⟨pN,xU⟩ := mem_iUnion.mp yy
  filter_upwards [isOpen_interior.mem_nhds xU] with y hy
  have e : y∈{t : M | b p t=1} := interior_subset hy
  change b p y=1 at e
  change (∑ i∈N,w i y)=1
  rw [sum,Finset.prod_eq_zero pN (by rw [e,sub_self]),sub_zero]

#print axioms actual_smooth_partition_from_spatial_cutoffs
#print axioms actual_spatial_collar_compact_neighborhood_partition
end
end EMClassification.Tod3.SpinClifford
