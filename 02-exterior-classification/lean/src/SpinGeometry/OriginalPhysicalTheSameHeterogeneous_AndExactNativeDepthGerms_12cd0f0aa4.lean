import integration_tod3.SpinActualOneOriginalCompactSphericalCutProducesTheEntireSmoothProperHeightWithTheUnshiftedTailClocks
import C30RSeatSpin.OriginalPhysicalEveryDistinctActualEndAngleHasZeroFirstSingularHomologyBeforeAnySphereIdentification

/-! The actual counted log collars may have distinct angular types.
Their native radii still give the proper height for compact physical
Dirac tests. On each deep room both the depth used under differentiation
and the global cutoff height agree with the original radius as germs.
A reflection exchanging the real ends preserves that same height. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

universe u v w
variable {M : Type u} {I : Type v} {Y : I→Type w}
  [TopologicalSpace M] [∀i,TopologicalSpace (Y i)]
  [∀i,CompactSpace (Y i)] [ChartedSpace SpaceModel M] [Fintype I]

def actualSpinTheSameHeterogeneousOriginalCutHeightCover
    (C : ∀i,ActualTopologicalProductCollar M (Y i)) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i) (b₀ : ∀ i,0≤b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M)))
    (raw : ∀ i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U)
    (core : IsCompact (originalDistinctAngularEndCut C b (Finset.univ : Finset I))) :
    ActualSpinEndHeightCover M I := by
  classical
  let V := fun i=>(actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i) : Set M)
  let d := fun i=>actualSpinNativeSmoothCutHeightProfile (b i) ∘ actualSpinRawOriginalCollarClock (C i)
  have original (i : I) {x : M} (hx : x∈V i) :
      ∃ h : x∈((C i).U : Set M),b i<((C i).coordinates ⟨x,h⟩).2.val :=
    (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mp hx
  have vOpen (i : I) : IsOpen (V i) := (actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i)).isOpen
  have dS (i : I) : ContMDiffOn CutModel RModel ∞ (d i) (V i) :=
    ((actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail (b i)).1.contMDiff.comp_contMDiffOn
      (raw i)).mono (fun _ hx=>(original i hx).choose)
  refine {tail:=V, depth:=d, tailOpen:=vOpen, depthSmooth:=dS, depthNonnegative:=?_, sep:=?_, buffer:=?_, core:=?_}
  · intro i x hx
    obtain ⟨h,r⟩ := original i hx
    have H := actual_spin_native_cut_height_profile_is_bounded_below_by_the_original_depth_minus_its_cut
      (b i) (actualSpinRawOriginalCollarClock (C i) x) (b₀ i)
    change 0≤actualSpinNativeSmoothCutHeightProfile (b i) (actualSpinRawOriginalCollarClock (C i) x)
    rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ h] at H ⊢
    exact (sub_nonneg.mpr r.le).trans H
  · intro i j ne
    exact (sep ne).mono (fun _ hx=>(original i hx).choose) (fun _ hx=>(original j hx).choose)
  · intro i
    let S := {x : M|∃ h : x∈((C i).U : Set M),b i+1≤((C i).coordinates ⟨x,h⟩).2.val}
    have Sc : IsClosed S := (C i).closedTail _ ((hb i).trans (by linarith))
    refine (closure_minimal ?_ Sc).trans ?_
    · rintro x ⟨hx,h⟩
      obtain ⟨xu,_⟩ := original i hx
      refine ⟨xu,?_⟩
      by_contra! bad
      have r := (actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail (b i)).2.1 _ bad.le
      change 1<actualSpinNativeSmoothCutHeightProfile (b i) (actualSpinRawOriginalCollarClock (C i) x) at h
      rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ xu,r] at h
      linarith only [h,bad]
    · rintro x ⟨xu,hr⟩
      exact (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mpr
        ⟨xu,(show b i<b i+1 from by linarith).trans_le hr⟩
  · intro s _
    let S := fun i=>{x : M|x∈V i ∧ s<d i x}
    let K := originalDistinctAngularEndCut C b (Finset.univ : Finset I)
    let band := fun (i : I) (v : Y i×Icc (b i) (b i+s))=>
      ((C i).coordinates.symm (v.1,⟨v.2.val,(hb i).trans_le v.2.property.1⟩)).val
    let B := fun i=>range (band i)
    have Bc (i : I) : IsCompact (B i) := by
      let _ : CompactSpace (Icc (b i) (b i+s)) := isCompact_iff_compactSpace.mp isCompact_Icc
      have c : Continuous (band i) := continuous_subtype_val.comp ((C i).coordinates.symm.continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
      exact isCompact_range c
    have cl : IsClosed (⋃ i,S i)ᶜ := (isOpen_iUnion (fun i=>
      (dS i).continuousOn.isOpen_inter_preimage (vOpen i) isOpen_Ioi)).isClosed_compl
    apply (core.union (isCompact_iUnion Bc)).of_isClosed_subset cl
    intro x hx
    by_cases ink : x∈K
    · exact Or.inl ink
    · right
      have e : ∃ i,x∉(C i).closedCore (b i) := by
        by_contra! all
        exact ink (fun i _=>all i)
      obtain ⟨i,hi⟩ := e
      change ¬ (∀ h : x∈((C i).U : Set M),((C i).coordinates ⟨x,h⟩).2.val≤b i) at hi
      obtain ⟨xu,loc⟩ := not_forall.mp hi
      have rad := lt_of_not_ge loc
      have xV := (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mpr ⟨xu,rad⟩
      have le : d i x≤s := le_of_not_gt (fun h=>hx (mem_iUnion.mpr ⟨i,xV,h⟩))
      have D := actual_spin_native_cut_height_profile_is_bounded_below_by_the_original_depth_minus_its_cut
        (b i) (actualSpinRawOriginalCollarClock (C i) x) (b₀ i)
      change _≤d i x at D
      rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ xu] at D
      have upper : ((C i).coordinates ⟨x,xu⟩).2.val≤b i+s := by linarith only [D,le]
      let z := (C i).coordinates ⟨x,xu⟩
      let v : Y i×Icc (b i) (b i+s) := (z.1,⟨z.2.val,rad.le,upper⟩)
      refine mem_iUnion.mpr ⟨i,v,?_⟩
      have eq : (v.1,(⟨v.2.val,(hb i).trans_le v.2.property.1⟩ : Ioi (C i).lower))=z :=
        Prod.ext rfl (Subtype.ext rfl)
      change ((C i).coordinates.symm (v.1,⟨v.2.val,(hb i).trans_le v.2.property.1⟩)).val=x
      rw [eq]
      exact congrArg Subtype.val ((C i).coordinates.symm_apply_apply ⟨x,xu⟩)

theorem actual_spin_the_same_heterogeneous_original_cut_height_reads_each_unshifted_native_depth
    (C : ∀i,ActualTopologicalProductCollar M (Y i)) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i) (b₀ : ∀ i,0≤b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M)))
    (raw : ∀ i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U)
    (core : IsCompact (originalDistinctAngularEndCut C b (Finset.univ : Finset I)))
    (i : I) (x : M) (hx : x∈((C i).U : Set M))
    (far : b i+2≤((C i).coordinates ⟨x,hx⟩).2.val) :
    (actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core).height x=((C i).coordinates ⟨x,hx⟩).2.val := by
  let H := actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core
  have idx : x∈H.tail i :=
    (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mpr
      ⟨hx,(show b i<b i+2 from by linarith).trans_le far⟩
  change H.height x=_
  rw [H.height_on_end i idx]
  change actualSpinDepthProfile (actualSpinNativeSmoothCutHeightProfile (b i) (actualSpinRawOriginalCollarClock (C i) x))=_
  rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx,
    (actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail (b i)).2.2 _ far]
  exact actual_spin_depth_profile_far _ ((le_add_of_nonneg_left (b₀ i)).trans far)

/-- A pointwise asymptotic identification is insufficient under the
true Dirac gradient. The equality here holds on the actual open
deep subcollar with that same angular label and native depth. -/
theorem actual_spin_the_deep_heterogeneous_end_has_the_original_log_depth_as_a_germ_in_both_consumers
    (C : ∀i,ActualTopologicalProductCollar M (Y i)) (b : I→ℝ)
    (hb : ∀ i,(C i).lower<b i) (b₀ : ∀ i,0≤b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M)))
    (raw : ∀ i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U)
    (core : IsCompact (originalDistinctAngularEndCut C b (Finset.univ : Finset I)))
    (i : I) (x : M) (hx : x∈((C i).U : Set M))
    (far : b i+2<((C i).coordinates ⟨x,hx⟩).2.val) :
    let D:=actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core
    (D.depth i =ᶠ[𝓝 x] actualSpinRawOriginalCollarClock (C i)) ∧
      (D.height =ᶠ[𝓝 x] actualSpinRawOriginalCollarClock (C i)) := by
  intro D
  let V := ((C i).U : Set M) ∩ (actualSpinRawOriginalCollarClock (C i)) ⁻¹' Ioi (b i+2)
  have Vo : IsOpen V :=
    (raw i).continuousOn.isOpen_inter_preimage (C i).U.isOpen isOpen_Ioi
  have mx : x∈V := ⟨hx, by
    change b i+2<actualSpinRawOriginalCollarClock (C i) x
    rwa [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx]⟩
  have seen : ∀ᶠ y in 𝓝 x,y∈V := Vo.mem_nhds mx
  constructor
  · filter_upwards [seen] with y hy
    change actualSpinNativeSmoothCutHeightProfile (b i) (actualSpinRawOriginalCollarClock (C i) y) =
      actualSpinRawOriginalCollarClock (C i) y
    exact (actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail
      (b i)).2.2 _ (le_of_lt hy.2)
  · filter_upwards [seen] with y hy
    have deep : b i+2≤((C i).coordinates ⟨y,hy.1⟩).2.val := by
      have h : b i+2<actualSpinRawOriginalCollarClock (C i) y := hy.2
      rw [←actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hy.1]
      exact h.le
    rw [actual_spin_the_same_heterogeneous_original_cut_height_reads_each_unshifted_native_depth
      C b hb b₀ sep raw core i y hy.1 deep,
      actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hy.1]

theorem actual_spin_the_same_heterogeneous_original_cut_height_is_even_under_its_true_end_exchange
    (C : ∀i,ActualTopologicalProductCollar M (Y i)) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i) (b₀ : ∀ i,0≤b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M)))
    (raw : ∀ i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U)
    (core : IsCompact (originalDistinctAngularEndCut C b (Finset.univ : Finset I)))
    (ρ : M→M) (swap : I≃I) (fixed : ∀ i,b (swap i)=b i)
    (domains : ∀ i x,ρ x∈((C (swap i)).U : Set M)↔x∈((C i).U : Set M))
    (read : ∀ i x,x∈((C i).U : Set M)→actualSpinRawOriginalCollarClock (C (swap i)) (ρ x)=actualSpinRawOriginalCollarClock (C i) x) :
    ∀ x,(actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core).height (ρ x)=
      (actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core).height x := by
  classical
  let H := actualSpinTheSameHeterogeneousOriginalCutHeightCover C b hb b₀ sep raw core
  have D (i : I) (x : M) : ρ x∈H.tail (swap i)↔x∈H.tail i := by
    change ρ x∈(actualSpinTrueOpenTailAbovePhysicalHeight (C (swap i)) (b (swap i)) : Set M)↔
      x∈(actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i) : Set M)
    rw [actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate,
      actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate]
    constructor
    · rintro ⟨hx,deep⟩
      have xu := (domains i x).mp hx
      refine ⟨xu,?_⟩
      rw [←actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ xu,
        ←read i x xu,actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx,←fixed]
      exact deep
    · rintro ⟨xu,deep⟩
      have hx := (domains i x).mpr xu
      refine ⟨hx,?_⟩
      rw [←actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx,
        read i x xu,actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ xu,fixed]
      exact deep
  have equiv (i : I) (x : M) : H.localHeight (swap i) (ρ x)=H.localHeight i x := by
    by_cases hx : x∈H.tail i
    · have xu : x∈((C i).U : Set M) := by
        exact ((actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mp hx).choose
      have dx : H.depth (swap i) (ρ x)=H.depth i x := by
        change actualSpinNativeSmoothCutHeightProfile (b (swap i)) (actualSpinRawOriginalCollarClock (C (swap i)) (ρ x))=
          actualSpinNativeSmoothCutHeightProfile (b i) (actualSpinRawOriginalCollarClock (C i) x)
        rw [fixed,read i x xu]
      simp only [ActualSpinEndHeightCover.localHeight,(D i x).mpr hx,hx,ite_true,dx]
    · have hx' : ρ x∉H.tail (swap i) := fun h=>hx ((D i x).mp h)
      simp only [ActualSpinEndHeightCover.localHeight,hx,hx',ite_false]
  intro x
  change (∑ i,H.localHeight i (ρ x))=∑ i,H.localHeight i x
  calc
    _=∑ i,H.localHeight (swap i) (ρ x) := (swap.sum_comp (fun i=>H.localHeight i (ρ x))).symm
    _=_ := Finset.sum_congr rfl (fun i _=>equiv i x)

#print axioms actual_spin_the_deep_heterogeneous_end_has_the_original_log_depth_as_a_germ_in_both_consumers
#print axioms actualSpinTheSameHeterogeneousOriginalCutHeightCover
#print axioms actual_spin_the_same_heterogeneous_original_cut_height_reads_each_unshifted_native_depth
#print axioms actual_spin_the_same_heterogeneous_original_cut_height_is_even_under_its_true_end_exchange
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
