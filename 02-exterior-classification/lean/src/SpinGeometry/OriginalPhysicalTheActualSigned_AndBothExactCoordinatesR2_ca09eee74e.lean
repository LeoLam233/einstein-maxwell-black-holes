import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Use the very same signed material product of the finite double.
Only the given angular reading is localized. The true inward normal
keeps its original value on both pages, and the inverse returns their
own marked physical point, including the zero-radius face. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_genuine_signed_finite_material_product_has_its_actual_open_convex_crossing_chart_with_literal_inversion_and_reflection
    {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Set X) (vo : IsOpen V) (a : ℝ) (ap : 0<a) (p : Y)
    (J : V≃ₜ Y×Ioo (-a) a)
    (θ : OpenPartialHomeomorph Y E) (cv : Convex ℝ θ.target)
    (T : F≃L[ℝ] (ℝ×E)) :
    let B := Ioo (-a) a
    ∃ K : OpenPartialHomeomorph X F,
      (∀x,x∈K.source↔∃h:x∈V,(J ⟨x,h⟩).1∈θ.source) ∧
      K.target=T ⁻¹' (B×ˢθ.target) ∧ Convex ℝ K.target ∧
      (∀q:V,T (K q.val)=((J q).2.val,θ (J q).1)) ∧
      (∀y∈θ.source,∀ t:B,K.symm (T.symm (t.val,θ y))=(J.symm (y,t)).val) ∧
      ∀(ρ : X≃ₜ X) (keep : ∀q:V,ρ q.val∈V),
        (∀q:V,let w : V := ⟨ρ q.val,keep q⟩
          (J w).1=(J q).1 ∧ (J w).2.val= -(J q).2.val) →
        ∀x∈K.source,ρ x∈K.source ∧ T (K (ρ x))=(- (T (K x)).1,(T (K x)).2) := by
  intro B
  let b : B := ⟨0,by constructor <;> linarith only [ap]⟩
  letI : Nonempty B := ⟨b⟩
  letI : Nonempty V := ⟨J.symm (p,b)⟩
  let e := vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V→X)
  let d := (isOpen_Ioo : IsOpen B).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : B→ℝ)
  have es : e.source=univ := vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have et : e.target=V :=
    (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _).trans Subtype.range_coe
  have er (x:V) : e x=x.val :=
    congrFun (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : V→X)) x
  have ds : d.source=univ := (isOpen_Ioo : IsOpen B).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have dt : d.target=B :=
    ((isOpen_Ioo : IsOpen B).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _).trans Subtype.range_coe
  have dr (x:B) : d x=x.val :=
    congrFun ((isOpen_Ioo : IsOpen B).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : B→ℝ)) x
  have inv (x:V) : e.symm x.val=x := by
    rw [←er x]
    exact e.left_inv (es.symm ▸ mem_univ x)
  let C := e.symm.trans J.toOpenPartialHomeomorph
  have cs : C.source=V := by
    change (e.symm.trans J.toOpenPartialHomeomorph).source=V
    rw [OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,preimage_univ,inter_univ]
    exact et
  have ct : C.target=univ := by
    change (e.symm.trans J.toOpenPartialHomeomorph).target=univ
    rw [OpenPartialHomeomorph.trans_target,Homeomorph.toOpenPartialHomeomorph_target]
    change univ ∩ J.symm ⁻¹' e.source=_
    rw [es,preimage_univ,inter_univ]
  have cr (x:V) : C x.val=J x := by
    change J (e.symm x.val)=_
    rw [inv x]
  let D := θ.prod d
  have qs : D.source=θ.source×ˢ(univ:Set B) := by
    change θ.source×ˢd.source=_
    rw [ds]
  have qt : D.target=θ.target×ˢB := by
    change θ.target×ˢd.target=_
    rw [dt]
  let L := (Homeomorph.prodComm E ℝ).trans T.symm.toHomeomorph
  let K := (C.trans D).trans L.toOpenPartialHomeomorph
  have ks (x:X) : x∈K.source↔∃h:x∈V,(J ⟨x,h⟩).1∈θ.source := by
    change x∈((C.trans D).trans L.toOpenPartialHomeomorph).source↔_
    rw [OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ,inter_univ,OpenPartialHomeomorph.trans_source,cs,qs]
    constructor
    · rintro ⟨h,h'⟩
      have w : (C x).1∈θ.source := h'.1
      refine ⟨h,?_⟩
      have same := congrArg Prod.fst (cr (⟨x,h⟩:V))
      exact same ▸ w
    · rintro ⟨h,h'⟩
      refine ⟨h,⟨?_,mem_univ _⟩⟩
      change (C (⟨x,h⟩:V).val).1∈θ.source
      rwa [cr]
  have kt : K.target=T ⁻¹' (B×ˢθ.target) := by
    change ((C.trans D).trans L.toOpenPartialHomeomorph).target=_
    rw [OpenPartialHomeomorph.trans_target,Homeomorph.toOpenPartialHomeomorph_target,univ_inter,
      OpenPartialHomeomorph.trans_target,ct,preimage_univ,inter_univ,qt]
    ext x
    change ((T x).2∈θ.target ∧ (T x).1∈B)↔ _
    exact and_comm
  have cvK : Convex ℝ K.target := by
    intro x hx y hy u v hu hv huv
    rw [kt] at hx hy ⊢
    change T (u • x+v • y)∈B×ˢθ.target
    rw [map_add,map_smul,map_smul]
    exact ((convex_Ioo (𝕜:=ℝ) (-a) a).prod cv) hx hy hu hv huv
  have kw (q:V) : T (K q.val)=((J q).2.val,θ (J q).1) := by
    change T (T.symm (d (C q.val).2,θ (C q.val).1))=_
    rw [T.apply_symm_apply,cr,dr]
  refine ⟨K,ks,kt,cvK,kw,?_,?_⟩
  · intro y hy t
    let q := J.symm (y,t)
    have eq : J q=(y,t) := J.apply_symm_apply _
    have hq : q.val∈K.source := (ks q.val).mpr ⟨q.property,by
      change (J q).1∈θ.source
      rwa [eq]⟩
    have Q : K q.val=T.symm (t.val,θ y) := by
      apply T.injective
      rw [kw,T.apply_symm_apply,eq]
    rw [←Q,K.left_inv hq]
  · intro ρ keep reflect x hx
    obtain ⟨h,hθ⟩ := (ks x).mp hx
    let q : V := ⟨x,h⟩
    let z : V := ⟨ρ q.val,keep q⟩
    obtain ⟨angle,radial⟩ := reflect q
    change (J z).1=(J q).1 at angle
    change (J z).2.val= -(J q).2.val at radial
    refine ⟨(ks (ρ x)).mpr ⟨keep q,?_⟩,?_⟩
    · change (J z).1∈θ.source
      exact angle.symm ▸ hθ
    · change T (K z.val)=(- (T (K q.val)).1,(T (K q.val)).2)
      rw [kw z,kw q,angle,radial]

#print axioms the_same_genuine_signed_finite_material_product_has_its_actual_open_convex_crossing_chart_with_literal_inversion_and_reflection
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
