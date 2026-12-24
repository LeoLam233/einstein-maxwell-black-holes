import integration_tod3.SpinActualCubeMeasure

/-! Finite-cell integrability and the three Fubini readings required
by the actual Euclidean Poincaré inequality. Inputs are the real
continuous functions and their genuine first partials. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem actual_integrable_near_compactSupport
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (K : Set X) (hK : IsCompact K) (supp : ∀ᵐ x ∂μ,x∈K)
    (u : X→ℝ) (hu : Continuous u) : Integrable u μ := by
  obtain ⟨M,hM⟩ := (hK.image hu.norm).bddAbove
  refine ⟨hu.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C:=M) ?_⟩
  exact supp.mono (fun y hy=>hM ⟨y,hy,rfl⟩)

theorem actual_cube_axisCycle
    (μ ν κ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    MeasurePreserving (fun y : CubePoint=>((y.1.2,y.2),y.1.1))
      (cubeProbability μ ν κ) (cubeProbability ν κ μ) := by
  have A := measurePreserving_prodAssoc μ ν κ
  have S : MeasurePreserving (Prod.swap : ℝ×(ℝ×ℝ)→(ℝ×ℝ)×ℝ)
      (μ.prod (ν.prod κ)) ((ν.prod κ).prod μ) := Measure.measurePreserving_swap
  exact S.comp A

theorem actual_cube_axis_marginal_read {μ ν : Measure ℝ} {κ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (u : CubePoint→ℝ) (hu : Integrable u (cubeProbability μ ν κ)) :
    Integrable (fun y : ℝ×ℝ=>∫ t,u (y,t) ∂κ) (μ.prod ν) ∧
    (∫ y : ℝ×ℝ,∫ t,u (y,t) ∂κ ∂μ.prod ν)=(∫ y,u y ∂cubeProbability μ ν κ) :=
  ⟨hu.integral_prod_left,(integral_prod _ hu).symm⟩

theorem actual_cube_lebesgue_poincare
    (a c e h : ℝ) (h0 : 0<h)
    (f fx fy fz : ℝ→ℝ→ℝ→ℝ)
    (cf : Continuous (fun y : CubePoint=>f y.1.1 y.1.2 y.2))
    (cx : Continuous (fun y : CubePoint=>fx y.1.1 y.1.2 y.2))
    (cy : Continuous (fun y : CubePoint=>fy y.1.1 y.1.2 y.2))
    (cz : Continuous (fun y : CubePoint=>fz y.1.1 y.1.2 y.2))
    (dx : ∀ x y z,HasDerivAt (fun t=>f t y z) (fx x y z) x)
    (dy : ∀ x y z,HasDerivAt (fun t=>f x t z) (fy x y z) y)
    (dz : ∀ x y z,HasDerivAt (fun t=>f x y t) (fz x y z) z) :
    let C := cubeCell a c e h
    let F := fun y : CubePoint=>f y.1.1 y.1.2 y.2
    let m := h⁻¹^3*(∫ y in C,F y ∂cubeLebesgue)
    (∫ y in C,(F y-m)^2 ∂cubeLebesgue) ≤ (3/2)*h^2*
      ((∫ y in C,(fx y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fy y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)+
       (∫ y in C,(fz y.1.1 y.1.2 y.2)^2 ∂cubeLebesgue)) := by
  let μ := intervalCellProb a (a+h)
  let ν := intervalCellProb c (c+h)
  let κ := intervalCellProb e (e+h)
  let C := cubeProbability μ ν κ
  let C₁ := cubeProbability ν κ μ
  let C₂ := cubeProbability κ μ ν
  let K := (Icc a (a+h) ×ˢ Icc c (c+h)) ×ˢ Icc e (e+h)
  let K₁ := (Icc c (c+h) ×ˢ Icc e (e+h)) ×ˢ Icc a (a+h)
  let K₂ := (Icc e (e+h) ×ˢ Icc a (a+h)) ×ˢ Icc c (c+h)
  have ab : a<a+h := lt_add_of_pos_right _ h0
  have cd : c<c+h := lt_add_of_pos_right _ h0
  have ef : e<e+h := lt_add_of_pos_right _ h0
  have : IsProbabilityMeasure μ := actual_intervalCell_isProbability ab
  have : IsProbabilityMeasure ν := actual_intervalCell_isProbability cd
  have : IsProbabilityMeasure κ := actual_intervalCell_isProbability ef
  have k0 : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have k1 : IsCompact K₁ := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have k2 : IsCompact K₂ := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have e0 : ∀ᵐ y ∂C,y∈K := (cube_actual_cell_in_Icc a _ c _ e _ ab cd ef).mono
    (fun _ p=>⟨⟨p.1,p.2.1⟩,p.2.2⟩)
  have e1 : ∀ᵐ y ∂C₁,y∈K₁ := (cube_actual_cell_in_Icc c _ e _ a _ cd ef ab).mono
    (fun _ p=>⟨⟨p.1,p.2.1⟩,p.2.2⟩)
  have e2 : ∀ᵐ y ∂C₂,y∈K₂ := (cube_actual_cell_in_Icc e _ a _ c _ ef ab cd).mono
    (fun _ p=>⟨⟨p.1,p.2.1⟩,p.2.2⟩)
  have g1 := actual_integrable_near_compactSupport K k0 e0 _ cf
  have g2 := actual_integrable_near_compactSupport K k0 e0 _ (cf.pow 2)
  have sp : ∀ᵐ y ∂C.prod C,y∈K×ˢK := by
    have first : MeasurePreserving Prod.fst (C.prod C) C := measurePreserving_fst
    have last : MeasurePreserving Prod.snd (C.prod C) C := measurePreserving_snd
    filter_upwards [first.quasiMeasurePreserving.ae e0,last.quasiMeasurePreserving.ae e0] with y hy hz
    exact ⟨hy,hz⟩
  have g3 := actual_integrable_near_compactSupport (K×ˢK) (k0.prod k0) sp _
    (((cf.comp continuous_fst).sub (cf.comp continuous_snd)).pow 2)
  have cx1 : Continuous (fun t : CubePoint=>fx t.2 t.1.1 t.1.2) :=
    cx.comp (show Continuous (fun t : CubePoint=>((t.2,t.1.1),t.1.2)) by fun_prop)
  have cy2 : Continuous (fun t : CubePoint=>fy t.1.2 t.2 t.1.1) :=
    cy.comp (show Continuous (fun t : CubePoint=>((t.1.2,t.2),t.1.1)) by fun_prop)
  have ix := actual_integrable_near_compactSupport K₁ k1 e1 _ (cx1.pow 2)
  have iy := actual_integrable_near_compactSupport K₂ k2 e2 _ (cy2.pow 2)
  have iz := actual_integrable_near_compactSupport K k0 e0 _ (cz.pow 2)
  obtain ⟨ixm,ex⟩ := actual_cube_axis_marginal_read (μ:=ν) (ν:=κ) (κ:=μ) _ ix
  obtain ⟨iym,ey⟩ := actual_cube_axis_marginal_read (μ:=κ) (ν:=μ) (κ:=ν) _ iy
  obtain ⟨izm,ez⟩ := actual_cube_axis_marginal_read (μ:=μ) (ν:=ν) (κ:=κ) _ iz
  have R1 := actual_cube_axisCycle μ ν κ
  have R2 := (actual_cube_axisCycle ν κ μ).comp R1
  have qx : (∫ y,(fx y.2 y.1.1 y.1.2)^2 ∂C₁)=∫ y,(fx y.1.1 y.1.2 y.2)^2 ∂C := by
    have E : C.map (fun y : CubePoint=>((y.1.2,y.2),y.1.1))=C₁ := R1.map_eq
    rw [←E]
    exact integral_map R1.measurable.aemeasurable (cx1.pow 2).aestronglyMeasurable
  have qy : (∫ y,(fy y.1.2 y.2 y.1.1)^2 ∂C₂)=∫ y,(fy y.1.1 y.1.2 y.2)^2 ∂C := by
    have E : C.map (fun y : CubePoint=>((y.2,y.1.1),y.1.2))=C₂ := R2.map_eq
    rw [←E]
    exact integral_map R2.measurable.aemeasurable (cy2.pow 2).aestronglyMeasurable
  have P := actual_cube_Lebesgue_cell_variance a c e h h0 f fx fy fz
    (fun y z=>cx.comp (show Continuous (fun t : ℝ=>((t,y),z)) by fun_prop)) (fun x z=>cy.comp (show Continuous (fun t : ℝ=>((x,t),z)) by fun_prop))
    (fun x y=>cz.comp (show Continuous (fun t : ℝ=>((x,y),t)) by fun_prop)) dx dy dz g1 g2 g3 ixm iym izm
  change (∫ y : ℝ×ℝ,∫ t,(fx t y.1 y.2)^2 ∂μ ∂ν.prod κ)=
    (∫ y : CubePoint,(fx y.2 y.1.1 y.1.2)^2 ∂C₁) at ex
  change (∫ y : ℝ×ℝ,∫ t,(fy y.2 t y.1)^2 ∂ν ∂κ.prod μ)=
    (∫ y : CubePoint,(fy y.1.2 y.2 y.1.1)^2 ∂C₂) at ey
  change (∫ y : ℝ×ℝ,∫ t,(fz y.1 y.2 t)^2 ∂κ ∂μ.prod ν)=
    (∫ y : CubePoint,(fz y.1.1 y.1.2 y.2)^2 ∂C) at ez
  change (∫ y : CubePoint,(f y.1.1 y.1.2 y.2-(∫ r : CubePoint,f r.1.1 r.1.2 r.2 ∂C))^2 ∂C) ≤
    (3/2)*h^2*((∫ q : ℝ×ℝ,∫ t,(fx t q.1 q.2)^2 ∂μ ∂ν.prod κ)+
      (∫ q : ℝ×ℝ,∫ t,(fy q.2 t q.1)^2 ∂ν ∂κ.prod μ)+
      (∫ q : ℝ×ℝ,∫ t,(fz q.1 q.2 t)^2 ∂κ ∂μ.prod ν)) at P
  rw [ex,ey,ez,qx,qy] at P
  have changeMeasure (u : CubePoint→ℝ) : (∫ y,u y ∂C)=h⁻¹^3*(∫ y in cubeCell a c e h,u y ∂cubeLebesgue) :=
    actual_cubeCell_integral_probability a c e h h0 u
  simp only [changeMeasure] at P
  have H : 0<(h⁻¹)^3 := pow_pos (inv_pos.mpr h0) _
  dsimp only
  by_contra! hBad
  have Hlt := mul_lt_mul_of_pos_left hBad H
  apply (not_lt_of_ge ?_) Hlt
  convert P using 1; ring

#print axioms actual_cube_axisCycle
#print axioms actual_cube_axis_marginal_read
#print axioms actual_cube_lebesgue_poincare
end
end EMClassification.Tod3.SpinCompactness

