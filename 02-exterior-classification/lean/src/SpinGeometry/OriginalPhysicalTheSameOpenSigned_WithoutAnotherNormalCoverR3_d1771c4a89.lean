import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularCutoffHasItsExactTrueReflectionAndMeasuredSeamWithoutChoosingAnotherRadius

/-! The true signed products themselves supply the finite normal cover.
Compactness of the actual angular body and of a strictly shorter
normal interval proves the closed-band property in the original
Hausdorff double. The smooth cutoff retains these physical normals. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X I : Type*} {Y : I→Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace SpaceModel X] [Fintype I] [∀i,TopologicalSpace (Y i)] [∀i,CompactSpace (Y i)]

theorem the_actual_signed_product_rooms_supply_their_own_original_smooth_finite_cutoff_cover
    (s : X→ℝ) (sc : Continuous s)
    (O : I→Set X) (oo : ∀i,IsOpen (O i))
    (disj : Pairwise (fun i j=>Disjoint (O i) (O j)))
    (J : ∀i,O i≃ₜY i×Ioo (-(1/2:ℝ)) (1/2))
    (read : ∀i x,(J i x).2.val=s x.val)
    (cover : ∀x,s x∈Ioo (-(1/2:ℝ)) (1/2) → ∃i,x∈O i)
    (native : ∀i,ContMDiffOn CutModel RModel ∞ s (O i)) :
    let U := {x : X|0<s x}
    ∃ D : ActualPhysicalSphericalSeamNormalCover X I U,
      D.O=O ∧ (∀ i x,D.t i x=8*s x) ∧ ContMDiff CutModel RModel ∞ D.signed := by
  let U := {x : X|0<s x}
  have uo : IsOpen U := isOpen_lt continuous_const sc
  have front : frontier U⊆⋃i,O i := by
    intro x hx
    have lower : closure U⊆{y : X|0≤s y} :=
      closure_minimal (by intro y h; change 0≤s y; exact le_of_lt (show 0<s y from h))
        (isClosed_le continuous_const sc)
    have notU : x∉U := by
      intro h
      exact hx.2 (uo.interior_eq.symm ▸ h)
    have sx : s x=0 := le_antisymm (le_of_not_gt notU) (lower hx.1)
    exact mem_iUnion.mpr (cover x (by rw [sx]; norm_num))
  have scale : ContMDiff RModel RModel ∞ (fun v : ℝ=>(8:ℝ)*v) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  have band (i : I) : IsClosed {x : X| x∈O i ∧ |8*s x|≤3} := by
    let K := Icc (-(3/8:ℝ)) (3/8)
    have ck : IsCompact K := isCompact_Icc
    letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
    let j (z : K) : Ioo (-(1/2:ℝ)) (1/2) :=
      ⟨z.val,⟨lt_of_lt_of_le (by norm_num) z.property.1,lt_of_le_of_lt z.property.2 (by norm_num)⟩⟩
    have jc : Continuous j := continuous_subtype_val.subtype_mk _
    let f (p : Y i×K) : X := ((J i).symm (p.1,j p.2)).val
    have fc : Continuous f :=
      continuous_subtype_val.comp ((J i).symm.continuous.comp
        (continuous_fst.prodMk (jc.comp continuous_snd)))
    have exactImage : range f={x : X| x∈O i ∧ |8*s x|≤3} := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        let q := (J i).symm (p.1,j p.2)
        have sq : s q.val=p.2.val := by
          rw [←read i q]
          change ((J i) ((J i).symm (p.1,j p.2))).2.val=p.2.val
          rw [(J i).apply_symm_apply]
        refine ⟨q.property,?_⟩
        change |8*s q.val|≤3
        rw [sq]
        exact abs_le.mpr ⟨by linarith only [p.2.property.1],by linarith only [p.2.property.2]⟩
      · rintro ⟨hx,xb⟩
        let q : O i := ⟨x,hx⟩
        have sz : s x∈K := by
          obtain ⟨l,h⟩ := abs_le.mp xb
          exact ⟨by linarith only [l],by linarith only [h]⟩
        let z : K := ⟨s x,sz⟩
        have matchR : j z=(J i q).2 := Subtype.ext (read i q).symm
        refine ⟨((J i q).1,z),?_⟩
        change ((J i).symm ((J i q).1,j z)).val=x
        rw [matchR,Prod.eta,(J i).symm_apply_apply]
    rw [←exactImage]
    exact (isCompact_range fc).isClosed
  let D : ActualPhysicalSphericalSeamNormalCover X I U := {
    O := O
    openO := oo
    originalOpen := uo
    t := fun _ x=>8*s x
    regular := fun i=>scale.comp_contMDiffOn (native i)
    disjoint := disj
    sign := fun i x _=>by
      change (0<s x) ↔ 0<8*s x
      constructor <;> intro h <;> linarith only [h]
    seam := front
    closedBand := band }
  exact ⟨D,rfl,fun _ _=>rfl,D.global.1⟩

#print axioms the_actual_signed_product_rooms_supply_their_own_original_smooth_finite_cutoff_cover
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
