import C30RSeatSpin.OriginalTruncatedCoreModTwoOrdinaryPairChain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The exact C30R core, not a substitute with the same topology, is a
topological 3-manifold with boundary in the standard Lean half-space model.
The zero normal coordinate is precisely the actual original frontier. The
atlas is topological; neither differentiability nor duality is put in as
a class instance here. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set TopologicalSpace Function WithLp
open scoped Manifold
noncomputable section
set_option autoImplicit false

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)
private abbrev H₃ := EuclideanHalfSpace 3
private abbrev Rnonneg := Set.Ici (0 : ℝ)

private def halfPut (p : E₂×Rnonneg) : H₃ :=
  ⟨WithLp.toLp 2 (Fin.cons p.2.val (fun j=>p.1 j)),p.2.property⟩

private def halfGet (v : H₃) : E₂×Rnonneg :=
  (WithLp.toLp 2 (fun i=>v.val i.succ),⟨v.val 0,v.property⟩)

private theorem halfPut_get (p : E₂×Rnonneg) : halfGet (halfPut p)=p := by
  apply Prod.ext
  · apply (PiLp.homeomorph 2 (fun _ : Fin 2=>ℝ)).injective
    funext i
    rfl
  · rfl

private theorem halfGet_put (v : H₃) : halfPut (halfGet v)=v := by
  apply Subtype.ext
  apply (PiLp.homeomorph 2 (fun _ : Fin 3=>ℝ)).injective
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl

private theorem halfPut_continuous : Continuous halfPut := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_subtype_val.comp continuous_snd
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) j).comp continuous_fst

private theorem halfGet_continuous : Continuous halfGet := by
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp
    exact continuous_pi (fun i=>(PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) i.succ).comp continuous_subtype_val)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) 0).comp continuous_subtype_val).subtype_mk _

private def halfProduct : E₂×Rnonneg ≃ₜ H₃ where
  toFun := halfPut
  invFun := halfGet
  left_inv := halfPut_get
  right_inv := halfGet_put
  continuous_toFun := halfPut_continuous
  continuous_invFun := halfGet_continuous

private def halfInteriorOpens : Opens H₃ :=
  ⟨{x | 0<x.val 0},
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) 0).comp continuous_subtype_val)⟩

private def halfInteriorPut (w : E₃) : halfInteriorOpens :=
  ⟨halfPut (WithLp.toLp 2 (fun i=>w i.succ),⟨Real.exp (w 0),le_of_lt (Real.exp_pos _)⟩),
    Real.exp_pos _⟩

private def halfInteriorGet (v : halfInteriorOpens) : E₃ :=
  WithLp.toLp 2 (Fin.cons (Real.expOrderIso.symm ⟨v.val.val 0,v.property⟩)
    (fun j=>v.val.val j.succ))

private def fullSpaceIntoStrictHalfInterior : E₃ ≃ₜ halfInteriorOpens where
  toFun := halfInteriorPut
  invFun := halfInteriorGet
  left_inv := by
    intro x
    apply (PiLp.homeomorph 2 (fun _ : Fin 3=>ℝ)).injective
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact Real.expOrderIso.symm_apply_apply (x 0)
    · rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply (PiLp.homeomorph 2 (fun _ : Fin 3=>ℝ)).injective
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact congrArg Subtype.val (Real.expOrderIso.apply_symm_apply ⟨x.val.val 0,x.property⟩)
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply halfPut_continuous.comp
    apply Continuous.prodMk
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp
        (continuous_pi (fun i=>PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) i.succ))
    · exact (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) 0)).subtype_mk _
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · apply Real.expOrderIso.symm.continuous.comp
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) 0).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3=>ℝ) j.succ).comp
        (continuous_subtype_val.comp continuous_subtype_val)

private def strictHalfOPH : OpenPartialHomeomorph E₃ H₃ :=
  fullSpaceIntoStrictHalfInterior.toOpenPartialHomeomorph.trans
    (halfInteriorOpens.openPartialHomeomorphSubtypeCoe ⟨halfInteriorPut 0⟩)

private theorem strictHalf_mem (v : E₃) : v∈strictHalfOPH.source := by
  simp [strictHalfOPH]

private theorem strictHalf_value_positive (v : E₃) : 0<(strictHalfOPH v).val 0 :=
  (halfInteriorPut v).property

private def inwardWindow (r : ℝ) : Opens Rnonneg :=
  ⟨{x | x.val<r},isOpen_lt continuous_subtype_val continuous_const⟩

private def inwardWindowHomeo (r : ℝ) : Set.Ico (0 : ℝ) r ≃ₜ inwardWindow r where
  toFun t := ⟨⟨t.val,t.property.1⟩,t.property.2⟩
  invFun t := ⟨t.val.val,t.val.property,t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def inwardOPH (r : ℝ) (hr : 0<r) : OpenPartialHomeomorph (Set.Ico 0 r) Rnonneg := by
  letI : Nonempty (Set.Ico 0 r) := ⟨⟨0,le_rfl,hr⟩⟩
  exact (inwardWindowHomeo r).toOpenPartialHomeomorph.trans
    ((inwardWindow r).openPartialHomeomorphSubtypeCoe ⟨inwardWindowHomeo r ⟨0,le_rfl,hr⟩⟩)

private theorem inwardOPH_mem (r : ℝ) (hr : 0<r) (z : Set.Ico 0 r) :
    z∈(inwardOPH r hr).source := by
  simp [inwardOPH]

private theorem inwardOPH_coordinate (r : ℝ) (hr : 0<r) (z : Set.Ico 0 r) :
    (inwardOPH r hr z).val=z.val := rfl

variable {X A I : Type*} [TopologicalSpace X] [TopologicalSpace A] [T2Space X] [CompactSpace A]
variable [ChartedSpace E₃ X] [ChartedSpace E₂ A]
variable (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
variable (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)

local notation "K" => (Set.Elem (actualCollarTruncationCore C b J))

private def coreInteriorOpens : Opens K :=
  ⟨Subtype.val ⁻¹' interior (actualCollarTruncationCore C b J),isOpen_interior.preimage continuous_subtype_val⟩

private def interiorStillInX :
    (coreInteriorOpens C b J) ≃ₜ (⟨interior (actualCollarTruncationCore C b J),isOpen_interior⟩ : Opens X) where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,interior_subset p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def interiorChart (q : K) (hq : q.val∈interior (actualCollarTruncationCore C b J)) :
    {e : OpenPartialHomeomorph K H₃ // q∈e.source ∧ 0<(e q).val 0} := by
  let U := coreInteriorOpens C b J
  let V : Opens X := ⟨interior (actualCollarTruncationCore C b J),isOpen_interior⟩
  letI : Nonempty U := ⟨⟨q,hq⟩⟩
  let r := (U.openPartialHomeomorphSubtypeCoe ⟨⟨q,hq⟩⟩).symm
  let a := (interiorStillInX C b J).toOpenPartialHomeomorph
  let v := V.openPartialHomeomorphSubtypeCoe ⟨⟨q.val,hq⟩⟩
  let e := chartAt E₃ q.val
  have rq : q∈r.source := by
    change q∈(U.openPartialHomeomorphSubtypeCoe ⟨⟨q,hq⟩⟩).target
    rw [U.openPartialHomeomorphSubtypeCoe_target]
    exact hq
  have value : (r q).val=q := r.left_inv rq
  have vo : v (a (r q))=q.val := congrArg Subtype.val value
  have av : a (r q)∈v.source := by simp [v]
  have rs : r q∈a.source := by simp [a]
  have vers : v (a (r q))∈e.source := vo.symm ▸ mem_chart_source E₃ q.val
  refine ⟨(((r.trans a).trans v).trans e).trans strictHalfOPH,
    ⟨⟨⟨⟨rq,rs⟩,av⟩,vers⟩,strictHalf_mem _⟩,strictHalf_value_positive _⟩

private def inwardRealChart (i : J) (q : K) (hq : q.val∈(C i.val).U) :
    {e : OpenPartialHomeomorph K H₃ // q∈e.source ∧
      (e q).val 0=(actualSpinTrueCoreInwardCollarChart C b sep J i.val i.property ⟨q,hq⟩).2.val} := by
  let U := actualSpinTrueCoreCollarRoom C b J i.val
  let x : U := ⟨q,hq⟩
  letI : Nonempty U := ⟨x⟩
  let k := (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm
  let E := actualSpinTrueCoreInwardCollarChart C b sep J i.val i.property
  let e := chartAt E₂ (E x).1
  let a := E.toOpenPartialHomeomorph
  let inward := inwardOPH (b i.val-(C i.val).lower) (sub_pos.mpr (hb i.val))
  have hk : q∈k.source := by
    change q∈(U.openPartialHomeomorphSubtypeCoe ⟨x⟩).target
    rw [U.openPartialHomeomorphSubtypeCoe_target]
    exact hq
  have kx : k q=x := Subtype.ext (k.left_inv hk)
  have EG : k q∈a.source := by simp [a]
  have GS : a (k q)∈(e.prod inward).source := by
    change (E (k q)).1∈e.source ∧ (E (k q)).2∈inward.source
    rw [kx]
    exact ⟨mem_chart_source E₂ (E x).1,inwardOPH_mem _ _ _⟩
  have all (u : E₂×Rnonneg) : u∈halfProduct.toOpenPartialHomeomorph.source := by simp
  refine ⟨((k.trans a).trans (e.prod inward)).trans halfProduct.toOpenPartialHomeomorph,
    ⟨⟨⟨hk,EG⟩,GS⟩,all ((e.prod inward) (a (k q)))⟩,?_⟩
  change (inward (E (k q)).2).val=(E x).2.val
  rw [kx,inwardOPH_coordinate]

private def selectedCoreChart (q : K) :
    {e : OpenPartialHomeomorph K H₃ // q∈e.source ∧
      ((e q).val 0=0 ↔ q∈nativeActualCoreBoundary C b J)} := by
  classical
  by_cases h : q∈nativeActualCoreBoundary C b J
  · let pick := (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J q).mp h
    let i := pick.choose
    have hi : i∈J := pick.choose_spec.1
    have atRim : q.val∈actualSpinNativeCutSphere (C i) (b i) (hb i) := pick.choose_spec.2
    have hx : q.val∈(C i).U := by
      obtain ⟨a,eq⟩ := atRim
      rw [←eq]
      exact ((C i).coordinates.symm _).property
    let e := inwardRealChart C b hb sep J ⟨i,hi⟩ q hx
    have zero := (actual_spin_the_cut_sphere_is_exactly_inward_height_zero_in_its_own_open_relative_core_chart
      C b hb sep J i hi ⟨q,hx⟩).mp atRim
    exact ⟨e.val,e.property.1,⟨fun _=>h,fun _=>e.property.2.trans zero⟩⟩
  · have inte : q.val∈interior (actualCollarTruncationCore C b J) := by
      by_contra hn
      exact h ⟨subset_closure q.property,hn⟩
    let e := interiorChart C b J q inte
    exact ⟨e.val,e.property.1,⟨fun zero=>(ne_of_gt e.property.2 zero).elim,fun hit=>(h hit).elim⟩⟩

/-- The entire same physical truncation, with an actual standard half-space
chart chosen at every point. -/
@[instance_reducible]
def actualNativeCoreHalfChartedSpace : ChartedSpace H₃ K where
  atlas := range (fun q=> (selectedCoreChart C b hb sep J q).val)
  chartAt q := (selectedCoreChart C b hb sep J q).val
  mem_chart_source q := (selectedCoreChart C b hb sep J q).property.1
  chart_mem_atlas q := mem_range_self q

theorem the_genuine_original_compact_pair_is_one_halfspace_manifold_whose_model_boundary_is_its_actual_cut_spheres :
    letI := actualNativeCoreHalfChartedSpace C b hb sep J
    (𝓡∂ 3).boundary K = nativeActualCoreBoundary C b J := by
  letI := actualNativeCoreHalfChartedSpace C b hb sep J
  ext q
  change (𝓡∂ 3).IsBoundaryPoint q ↔ q∈nativeActualCoreBoundary C b J
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=((selectedCoreChart C b hb sep J q).val q).val 0 ↔ q∈nativeActualCoreBoundary C b J
  rw [eq_comm]
  exact (selectedCoreChart C b hb sep J q).property.2

#print axioms actualNativeCoreHalfChartedSpace
#print axioms the_genuine_original_compact_pair_is_one_halfspace_manifold_whose_model_boundary_is_its_actual_cut_spheres
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
