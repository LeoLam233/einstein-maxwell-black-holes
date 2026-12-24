import C30RSeatSpin.OriginalPhysicalTheActualFiniteDisjointAngularBodiesRetainTheirOwnChartsAndBothSmoothComponentReadingsR2
import C30RSeatSpin.OriginalPhysicalTheTrueSignedFiniteCollarRoomsWriteOneInwardBandAtTheirOwnUnchangedAngularPoints
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The continuous angular writer and the genuine signed physical rooms
write the same events. In the original spatial atlas their chart formula
is the fixed linear normal and the native angular chart. Hence the whole
inward band, including its boundary, is smooth in these same rooms. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {X I E F : Type*} {C : I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]
  [∀i,Nonempty (C i)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F X] [∀i,ChartedSpace E (C i)]
local notation "A" => 𝓘(ℝ,E)
local notation "B" => 𝓘(ℝ,F)
local notation "R" => 𝓘(ℝ,ℝ)

theorem the_actual_signed_finite_chart_writers_make_the_single_literal_inward_band_smooth
    (s : X→ℝ) (ρ : X≃ₜ X) (fix : ∀x,s x=0 → ρ x=x)
    (a : ℝ) (ap : 0<a) (U : I→Set X) (J : ∀i,U i≃ₜ C i×Ioo (-a) a)
    (covers : ∀x,s x∈Ioo (-a) a → ∃i,x∈U i)
    (read : ∀i x,(J i x).2.val=s x.val)
    (angular : ∀i (p : C i), ContMDiffOn A A ∞ (chartAt E p).symm (chartAt E p).target)
    (sameRoom : ∀i (p : C i) r (hr : r∈Ioo (-a) a),
      ∃ (V : Set (C i×ℝ)) (k : OpenPartialHomeomorph X F) (θ : OpenPartialHomeomorph (C i) E)
        (L : ℝ×E→L[ℝ] F),
        IsOpen V ∧ (p,r)∈V ∧ ContMDiffOn B B ∞ k.symm k.target ∧
        ContMDiffOn A A ∞ θ θ.source ∧
        ∀ z∈V,∃ hz : z.2∈Ioo (-a) a,z.1∈θ.source ∧
          L (z.2,θ z.1)∈k.target ∧
          ((J i).symm (z.1,⟨z.2,hz⟩)).val=k.symm (L (z.2,θ z.1))) :
    let Ω := Σi,C i
    letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    let W := (univ : Set Ω)×ˢIoo (-a) a
    ∃ ι : Ω×ℝ→X,ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ ι W ∧
      (∀ i (y : C i) r (hr : r∈Ioo (-a) a),ι (⟨i,y⟩,r)=((J i).symm (y,⟨r,hr⟩)).val) ∧
      (∀ y r,r∈Ioo (-a) a → s (ι (y,r))=r) ∧
      (∀ x,s x∈Ioo (-a) a → ∃ y,ι (y,s x)=x) ∧
      ∀ y,ρ (ι (y,0))=ι (y,0) := by
  classical
  let Ω := Σi,C i
  letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
  let W := (univ : Set Ω)×ˢIoo (-a) a
  obtain ⟨ι,_hc,literal,hclock,hcover,hfix⟩ :=
    the_same_true_signed_finite_collar_products_give_one_continuous_inward_writer_with_their_literal_angular_and_height_readings
      s ρ fix a ap U J covers read
  refine ⟨ι,?_,literal,hclock,hcover,hfix⟩
  change ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ ι W
  intro z hz
  let i := z.1.1
  let p : C i := z.1.2
  let e := actualAngularComponentRoom (C:=C) i
  have es : e.source=univ := actualAngularComponentRoom_source (C:=C) i
  have ze : z.1∈e.target := by
    have pe : p∈e.source := by rw [es]; exact mem_univ _
    have h := e.map_source pe
    change actualAngularComponentRoom (C:=C) i p∈e.target at h
    rwa [actualAngularComponentRoom_apply] at h
  have zp : e.symm z.1=p :=
    actualAngularComponentRoom_symm_apply (C:=C) i p
  let V₀ : Set (Ω×ℝ) := e.target×ˢ(univ : Set ℝ)
  let g : Ω×ℝ→C i×ℝ := fun x=>(e.symm x.1,x.2)
  have hg : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) ∞ g V₀ :=
    ((the_inward_room_reader_is_smooth_on_its_actual_open_angular_component i (angular i)).comp
      (contMDiff_fst.contMDiffOn) (fun x (hx : x∈V₀)=>hx.1)).prodMk contMDiff_snd.contMDiffOn
  have gz : g z=(p,z.2) := Prod.ext zp rfl
  obtain ⟨V,k,θ,L,vo,zm,bw,fw,written⟩ := sameRoom i p z.2 hz.2
  let V₁ := V₀ ∩ g ⁻¹' V
  have v₁o : IsOpen V₁ := hg.continuousOn.isOpen_inter_preimage
    (e.open_target.prod isOpen_univ) vo
  have z₁ : z∈V₁ := ⟨⟨ze,mem_univ _⟩,show g z∈V by rw [gz];exact zm⟩
  let ψ : C i×ℝ→F := fun x=>L (x.2,θ x.1)
  have ps : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ ψ V := by
    have θs : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) A ∞ (θ ∘ Prod.fst) V :=
      fw.comp contMDiff_fst.contMDiffOn (fun x hx=>(written x hx).choose_spec.1)
    have h₁ : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,ℝ×E)) ∞
        (fun x : C i×ℝ=>(x.2,θ x.1)) V :=
      (contMDiffOn_prod_module_iff (fun x : C i×ℝ=>(x.2,θ x.1))).mpr
        ⟨contMDiff_snd.contMDiffOn,θs⟩
    have h₂ : ContMDiff (𝓘(ℝ,ℝ×E)) B ∞ L :=
      contMDiff_iff_contDiff.mpr L.contDiff
    exact h₂.comp_contMDiffOn h₁
  have cg : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ (ψ ∘ g) V₁ :=
    ps.comp (hg.mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
  have w : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ (k.symm ∘ (ψ ∘ g)) V₁ :=
    bw.comp cg (fun x hx=>(written (g x) hx.2).choose_spec.2.1)
  have same : EqOn ι (k.symm ∘ (ψ ∘ g)) V₁ := by
    intro x hx
    obtain ⟨hr,_,_,eq⟩ := written (g x) hx.2
    have hleft : (⟨i,e.symm x.1⟩ : Ω)=x.1 := by
      rw [←actualAngularComponentRoom_apply (C:=C) i,e.right_inv hx.1.1]
    have both : (⟨i,e.symm x.1⟩,x.2)=x := Prod.ext hleft rfl
    calc
      ι x = ι (⟨i,e.symm x.1⟩,x.2) := congrArg ι both.symm
      _ = ((J i).symm ((g x).1,⟨(g x).2,hr⟩)).val :=
        literal i (e.symm x.1) x.2 hr
      _ = (k.symm ∘ (ψ ∘ g)) x := eq
  exact (((w.congr same) z z₁).contMDiffAt (v₁o.mem_nhds z₁)).contMDiffWithinAt

#print axioms the_actual_signed_finite_chart_writers_make_the_single_literal_inward_band_smooth
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
