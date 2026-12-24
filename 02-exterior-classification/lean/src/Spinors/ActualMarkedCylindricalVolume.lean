import integration_tod3.SpinActualPhysicalEndHeight
import integration_tod3.RestActualMassPositiveAtlas

/-! Unit cylindrical slabs imply the O(T) same-volume price on
the cutoffs' T-to-2T bands. The finitely many central slabs lie
in the true compact core, not in separately chosen cylinders. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology BigOperators NNReal ENNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_integer_annulus_volume_of_uniform_closed_slabs
    {M : Type*} [MeasurableSpace M] (μ : Measure M) (S : M→ℝ)
    (V : ℝ) (V₀ : 0≤V)
    (slab : ∀ k : ℕ,μ (S ⁻¹' Icc (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal V)
    (n : ℕ) (n₁ : 1≤n) :
    let W := S ⁻¹' Icc (n:ℝ) (2*(n:ℝ))
    μ W≠∞ ∧ μ.real W≤(3*V)*(n:ℝ) := by
  intro W
  let C := fun k : Fin (2*n+1)=>S ⁻¹' Icc (k.val:ℝ) ((k.val:ℝ)+1)
  have sub : W⊆⋃ k,C k := by
    intro x hx
    have H : S x∈Icc (n:ℝ) (2*(n:ℝ)) := hx
    have p : 0≤S x := (Nat.cast_nonneg n).trans H.1
    have a : ⌊S x⌋₊≤2*n := by
      have h : (⌊S x⌋₊:ℝ)≤2*(n:ℝ) := (Nat.floor_le p).trans H.2
      exact_mod_cast h
    let k : Fin (2*n+1) := ⟨⌊S x⌋₊,Nat.lt_succ_iff.mpr a⟩
    exact mem_iUnion.mpr ⟨k,Nat.floor_le p,(Nat.lt_floor_add_one (S x)).le⟩
  have E : μ (⋃ k,C k)≤∑ k,μ (C k) := by
    simpa only [tsum_fintype] using (measure_iUnion_le (μ:=μ) C)
  have cF (k : Fin (2*n+1)) : μ (C k)≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (slab k.val)
  have CF : μ (⋃ k,C k)≠∞ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun k _=>cF k)) E
  refine ⟨ne_top_of_le_ne_top CF (measure_mono sub),?_⟩
  have rb (k : Fin (2*n+1)) : μ.real (C k)≤V :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (slab k.val)).trans_eq (ENNReal.toReal_ofReal V₀)
  have first : μ.real W≤μ.real (⋃ k,C k) :=
    ENNReal.toReal_mono CF (measure_mono sub)
  have nL : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n₁
  calc
    _≤∑ k,μ.real (C k) := first.trans (measureReal_iUnion_fintype_le C)
    _≤∑ _ : Fin (2*n+1),V := Finset.sum_le_sum (fun k _=>rb k)
    _=(2*(n:ℝ)+1)*V := by simp [nsmul_eq_mul]
    _≤(3*V)*(n:ℝ) := (mul_le_mul_of_nonneg_right
      (show 2*(n:ℝ)+1≤3*(n:ℝ) from by linarith only [nL]) V₀).trans_eq (by ring)

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace SpaceModel M] [Fintype I]

theorem ActualSpinEndHeightCover.actual_unit_height_slabs_of_same_marked_ends
    (D : ActualSpinEndHeightCover M I) (μ : Measure M) [IsLocallyFiniteMeasure μ]
    (V : ℝ) (endBounds : ∀ (i : I) (k : ℕ),μ {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V) :
    ∃ W : ℝ,0≤W ∧ ∀ k : ℕ,μ (D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal W := by
  let K := {x | D.height x≤3}
  have Kc : IsCompact K := by
    change IsCompact {x | D.height x≤3}
    rw [D.height_actual_sublevel 3 (by norm_num)]
    exact D.core 3 (by norm_num)
  have KF : μ K≠∞ := Kc.measure_lt_top.ne
  let C := μ K+(Fintype.card I:ℝ≥0∞)*ENNReal.ofReal V
  have CF : C≠∞ := ENNReal.add_ne_top.mpr
    ⟨KF,ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card I)) ENNReal.ofReal_ne_top⟩
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro k
  rw [ENNReal.ofReal_toReal CF]
  by_cases low : k≤2
  · have Ksub : D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1)⊆K := by
      intro x hx
      change D.height x≤3
      have ia : D.height x≤(k:ℝ)+1 := hx.2
      have kb : (k:ℝ)≤2 := by exact_mod_cast low
      linarith only [ia,kb]
    exact (measure_mono Ksub).trans le_self_add
  · have hh : (2:ℝ)<(k:ℝ) := by exact_mod_cast lt_of_not_ge low
    let E := fun i=>{x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
    have Ksub : D.height ⁻¹' Icc (k:ℝ) ((k:ℝ)+1)⊆⋃ i,E i := by
      intro x hx
      have U : D.height x∈Icc (k:ℝ) ((k:ℝ)+1) := hx
      have P : x∈⋃ i,{y | y∈D.tail i ∧ 2<D.depth i y} := by
        by_contra! X
        have Y : x∈{y | D.height y≤2} := (D.height_actual_sublevel 2 le_rfl).symm ▸ X
        exact not_le_of_gt (hh.trans_le U.1) Y
      obtain ⟨i,xi,Di⟩ := mem_iUnion.mp P
      rw [D.height_on_end i xi,actual_spin_depth_profile_far _ Di.le] at U
      exact mem_iUnion.mpr ⟨i,xi,U⟩
    have Emeasure : μ (⋃ i,E i)≤∑ i,μ (E i) := by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ:=μ) E)
    refine ((measure_mono Ksub).trans Emeasure).trans ?_
    have b : (∑ i,μ (E i))≤∑ _ : I,ENNReal.ofReal V := Finset.sum_le_sum
      (fun i _=>endBounds i k)
    exact b.trans (by simp [C,nsmul_eq_mul])

#print axioms actual_integer_annulus_volume_of_uniform_closed_slabs
#print axioms ActualSpinEndHeightCover.actual_unit_height_slabs_of_same_marked_ends
end
end EMClassification.Tod3.SpinEnd
