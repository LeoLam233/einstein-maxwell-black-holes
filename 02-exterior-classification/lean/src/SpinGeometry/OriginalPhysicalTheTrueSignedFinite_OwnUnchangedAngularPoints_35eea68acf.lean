import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Instances.Real.Lemmas

/-! Glue the actual signed collar writers by dependent angular label.
The inward curve uses the same angular point and radius on the actual
height double. None of the compact angular bodies is put in one
artificial round coordinate chart. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_true_signed_finite_collar_products_give_one_continuous_inward_writer_with_their_literal_angular_and_height_readings
    {X I : Type*} {Y : I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]
    [∀i,Nonempty (Y i)]
    (s : X→ℝ) (ρ : X≃ₜ X) (fix : ∀x,s x=0 → ρ x=x)
    (a : ℝ) (ap : 0<a) (U : I→Set X)
    (J : ∀i,U i≃ₜ Y i×Ioo (-a) a)
    (cover : ∀x,s x∈Ioo (-a) a → ∃i,x∈U i)
    (read : ∀i x,(J i x).2.val=s x.val) :
    let Ω := Σ i,Y i
    let V := Ioo (-a) a
    ∃ ι : Ω×ℝ→X,ContinuousOn ι ((univ : Set Ω)×ˢV) ∧
      (∀ i (y : Y i) r (hr : r∈V),ι (⟨i,y⟩,r)=(J i).symm (y,⟨r,hr⟩)) ∧
      (∀ y r,r∈V → s (ι (y,r))=r) ∧
      (∀ x,s x∈V → ∃ y,ι (y,s x)=x) ∧
      ∀y,ρ (ι (y,0))=ι (y,0) := by
  classical
  intro Ω V
  have z0 : (0:ℝ)∈V := ⟨neg_lt_zero.mpr ap,ap⟩
  let ι (p : Ω×ℝ) : X :=
    let i := p.1.1
    let y := p.1.2
    let t : V := if h : p.2∈V then ⟨p.2,h⟩ else ⟨0,z0⟩
    ((J i).symm (y,t)).val
  have literal (i : I) (y : Y i) (r : ℝ) (hr : r∈V) :
      ι (⟨i,y⟩,r)=((J i).symm (y,⟨r,hr⟩)).val := by
    unfold ι
    exact congrArg (fun t : V=>((J i).symm (y,t)).val) (dif_pos hr)
  have hclock (y : Ω) (r : ℝ) (hr : r∈V) : s (ι (y,r))=r := by
    rcases y with ⟨i,y⟩
    rw [literal i y r hr,←read i ((J i).symm (y,⟨r,hr⟩)),(J i).apply_symm_apply]
  refine ⟨ι,?_,literal,hclock,?_,fun y=>fix _ (hclock y 0 z0)⟩
  · intro p hp
    let i := p.1.1
    let E : OpenPartialHomeomorph (Y i) Ω :=
      (Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph (Sigma.mk i)
    have applyE (y : Y i) : E y=⟨i,y⟩ :=
      congrFun ((Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph_apply (Sigma.mk i)) y
    have domain : E.source=univ :=
      (Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph_source _
    let N := E.target×ˢV
    have no : IsOpen N := E.open_target.prod isOpen_Ioo
    have pn : p∈N := by
      refine ⟨?_,hp.2⟩
      have t : p.1.2∈E.source := domain.symm ▸ mem_univ _
      have z := E.map_source t
      rw [applyE] at z
      exact z
    let g (z : N) : Y i×V := (E.symm z.val.1,⟨z.val.2,z.property.2⟩)
    have gc : Continuous g :=
      (E.symm.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun z=>z.property.1)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have wc : Continuous (fun z : N=>((J i).symm (g z)).val) :=
      continuous_subtype_val.comp ((J i).symm.continuous.comp gc)
    have eq (z : N) : ((J i).symm (g z)).val=ι z.val := by
      have a : (⟨i,E.symm z.val.1⟩ : Ω)=z.val.1 := by
        rw [←applyE,E.right_inv z.property.1]
      have pair : (⟨i,E.symm z.val.1⟩,z.val.2)=z.val := Prod.ext a rfl
      exact (literal i (E.symm z.val.1) z.val.2 z.property.2).symm.trans (congrArg ι pair)
    have onN : ContinuousOn ι N := continuousOn_iff_continuous_domRestrict.mpr (wc.congr eq)
    exact ((onN p pn).continuousAt (no.mem_nhds pn)).continuousWithinAt
  · intro x hx
    obtain ⟨i,xi⟩ := cover x hx
    let y := (J i ⟨x,xi⟩).1
    have r : (⟨s x,hx⟩ : V)=(J i ⟨x,xi⟩).2 := Subtype.ext (read i ⟨x,xi⟩).symm
    refine ⟨⟨i,y⟩,?_⟩
    rw [literal i y (s x) hx,r]
    exact congrArg Subtype.val ((J i).symm_apply_apply ⟨x,xi⟩)

#print axioms the_same_true_signed_finite_collar_products_give_one_continuous_inward_writer_with_their_literal_angular_and_height_readings
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
