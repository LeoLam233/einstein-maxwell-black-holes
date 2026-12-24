import integration_tod3.RestActualNoInnerProperRadius

/-! The original no-inner proof uses a globally defined proper clock/radius
pair. Derive it from the actual stationary product and its compact
single-tail cores. A clipped radial coordinate is enough: its germ is
exactly the physical Cartesian radius wherever it is used for speed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

def restMassActualCofinalRadius {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y SpaceModel) (a : ℝ) (x : Y) : ℝ := by
  classical
  exact if x∈e.source then max a ‖e x‖ else a

theorem rest_mass_actual_cofinal_radius_has_real_far_germ
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y SpaceModel) (a r : ℝ)
    (ar : a≤r) (x : Y) (hx : r<restMassActualCofinalRadius e a x) :
    x∈e.source ∧ r<‖e x‖ ∧ restMassActualCofinalRadius e a=ᶠ[𝓝 x](fun y=>‖e y‖) := by
  classical
  have xS : x∈e.source := by
    by_contra xS
    have H : restMassActualCofinalRadius e a x=a := ite_eq_right xS
    rw [H] at hx
    exact ar.not_gt hx
  have Hr : r<‖e x‖ := by
    have H : restMassActualCofinalRadius e a x=max a ‖e x‖ := ite_eq_left xS
    rw [H,lt_max_iff] at hx
    exact hx.resolve_left ar.not_gt
  have C : ContinuousAt (fun y=>‖e y‖) x :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds xS)).norm
  refine ⟨xS,Hr,?_⟩
  filter_upwards [e.open_source.eventually_mem xS,C.eventually (Ioi_mem_nhds (ar.trans_lt Hr))]
    with y hy yr
  exact (ite_eq_left hy : restMassActualCofinalRadius e a y=max a ‖e y‖).trans (max_eq_right yr.le)

theorem rest_mass_actual_cofinal_radius_produced_from_compact_cores
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y SpaceModel)
    (R a : ℝ) (Ra : R<a)
    (tailClosed : IsClosed {y : Y | y∈e.source ∧ a≤‖e y‖})
    (core : ∀ b>R,IsCompact {y : Y | ¬ (y∈e.source ∧ b<‖e y‖)}) :
    let ρ := restMassActualCofinalRadius e a
    Continuous ρ ∧ (∀ d : ℝ,IsCompact {y : Y | ρ y≤d}) := by
  intro ρ
  classical
  have rS (x : Y) (hx : x∈e.source) : ρ x=max a ‖e x‖ := ite_eq_left hx
  have r0 (x : Y) (hx : x∉{y : Y | y∈e.source ∧ a≤‖e y‖}) :
      ρ x=a := by
    by_cases h : x∈e.source
    · rw [rS x h,max_eq_left]
      exact le_of_not_ge (fun y=>hx ⟨h,y⟩)
    · exact ite_eq_right h
  have C : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x∈e.source
    · have N := e.open_source.eventually_mem hx
      have J : ρ=ᶠ[𝓝 x](fun y=>max a ‖e y‖) := N.mono rS
      have V : ContinuousAt (fun y=>max a ‖e y‖) x :=
        continuousAt_const.max (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).norm
      exact V.congr J.symm
    · have N := tailClosed.isOpen_compl.eventually_mem (show x∉{y : Y | y∈e.source ∧ a≤‖e y‖}
        from fun h=>hx h.1)
      have J : ρ=ᶠ[𝓝 x](fun _=>a) := N.mono r0
      exact continuousAt_const.congr J.symm
  refine ⟨C,fun d=>?_⟩
  let b := max a d
  apply (core b (Ra.trans_le (le_max_left a d))).of_isClosed_subset
    (isClosed_le C continuous_const)
  intro x hx h
  have H : d<ρ x := by
    rw [rS x h.1]
    exact (le_max_right a d).trans_lt (h.2.trans_le (le_max_right a ‖e x‖))
  exact not_lt_of_ge hx H

def restMassNativeProductClock {Y X : Type*} {E : Set X} (W : (ℝ×Y)≃E) (x : X) : ℝ := by
  classical
  exact if hx : x∈E then (W.symm ⟨x,hx⟩).1 else 0

def restMassNativeProductRadius {Y X : Type*} {E : Set X} (W : (ℝ×Y)≃E)
    (ρ : Y→ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x∈E then ρ (W.symm ⟨x,hx⟩).2 else 0

theorem rest_mass_actual_same_product_clock_radius_one_sided_proper
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {E : Set X}
    (W : (ℝ×Y)≃ₜ E) (ρ : Y→ℝ) (ρC : Continuous ρ)
    (ρK : ∀ d,IsCompact {y : Y | ρ y≤d}) :
    let c := restMassNativeProductClock W.toEquiv
    let radial := restMassNativeProductRadius W.toEquiv ρ
    ContinuousOn radial E ∧
    (∀ t y,c (W (t,y)).val=t ∧ radial (W (t,y)).val=ρ y) ∧
    ∀ a h r : ℝ,IsCompact (E∩{x : X | |c x-a|≤h ∧ radial x≤r}) := by
  intro c radial
  have rRead (x : E) : radial x.val=ρ (W.symm x).2 := dite_eq_left x.property
  have rhoCont : Continuous (fun x : E=>radial x.val) := by
    have T : Continuous (fun x : E=>ρ (W.symm x).2) :=
      ρC.comp (continuous_snd.comp W.symm.continuous)
    exact T.congr (fun x=>(rRead x).symm)
  have values (t : ℝ) (y : Y) : c (W (t,y)).val=t ∧ radial (W (t,y)).val=ρ y := by
    constructor
    · change restMassNativeProductClock W.toEquiv (W (t,y)).val=t
      unfold restMassNativeProductClock
      rw [dite_eq_left (W (t,y)).property]
      exact congrArg Prod.fst (W.symm_apply_apply (t,y))
    · exact (rRead (W (t,y))).trans (congrArg (fun p : ℝ×Y=>ρ p.2) (W.symm_apply_apply (t,y)))
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr rhoCont,values,?_⟩
  intro a h r
  let q := fun p : ℝ×Y=>(W p).val
  let K := Icc (a-h) (a+h)×ˢ{x : Y | ρ x≤r}
  have Cq : Continuous q := continuous_subtype_val.comp W.continuous
  have JC : IsCompact K := isCompact_Icc.prod (ρK r)
  have Eset : E∩{x : X | |c x-a|≤h ∧ radial x≤r}=q '' K := by
    ext x
    constructor
    · rintro ⟨hx,tx,rx⟩
      let p := W.symm ⟨x,hx⟩
      have T : W p=⟨x,hx⟩ := W.apply_symm_apply _
      have qx : q p=x := congrArg Subtype.val T
      change |c x-a|≤h at tx
      change radial x≤r at rx
      rw [←qx,(values p.1 p.2).1] at tx
      rw [←qx,(values p.1 p.2).2] at rx
      have A := abs_le.mp tx
      exact ⟨p,⟨⟨by linarith only [A.1],by linarith only [A.2]⟩,rx⟩,qx⟩
    · rintro ⟨⟨t,y⟩,⟨th,yh⟩,rfl⟩
      refine ⟨(W (t,y)).property,?_⟩
      change |c (W (t,y)).val-a|≤h ∧ radial (W (t,y)).val≤r
      rw [(values t y).1,(values t y).2]
      exact ⟨abs_le.mpr ⟨by linarith only [th.1],by linarith only [th.2]⟩,yh⟩
  rw [Eset]
  exact JC.image Cq

#print axioms rest_mass_actual_cofinal_radius_has_real_far_germ
#print axioms rest_mass_actual_cofinal_radius_produced_from_compact_cores
#print axioms rest_mass_actual_same_product_clock_radius_one_sided_proper
end
end EMClassification.Tod3.RestHarmonic
