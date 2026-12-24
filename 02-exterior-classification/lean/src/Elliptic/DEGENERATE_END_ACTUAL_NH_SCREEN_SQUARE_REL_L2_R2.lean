import integration_tod3.SpinActualCubeRellich

/-! Real two-dimensional compactness for the physical screen:
constant extension by a dummy unit interval is an isometry of
the same Lebesgue L². The derivative in the added direction
is exactly zero, and the true screen gradients retain their
integrals. No independent three-dimensional source is used. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def actualNHScreenSquare (a b : ℝ) : Set (ℝ×ℝ) :=
  Ioc a (a+1)×ˢ Ioc b (b+1)

def actualNHScreenSquareMeasure (a b : ℝ) : Measure (ℝ×ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (actualNHScreenSquare a b)

theorem actualNH_screen_square_measurable (a b : ℝ) : MeasurableSet (actualNHScreenSquare a b) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem actualNH_screen_square_unit_fiber_preserves_projection (a b : ℝ) :
    MeasurePreserving (Prod.fst : CubePoint→ℝ×ℝ)
      (cubeLebesgue.restrict (cubeCell a b 0 1)) (actualNHScreenSquareMeasure a b) := by
  let C := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have V : C univ=1 := by
    unfold C
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]
  have R : cubeLebesgue.restrict (cubeCell a b 0 1)=(actualNHScreenSquareMeasure a b).prod C := by
    change ((volume.prod (volume : Measure ℝ)).prod (volume : Measure ℝ)).restrict
      (actualNHScreenSquare a b×ˢ Ioc 0 (0+1))=(actualNHScreenSquareMeasure a b).prod C
    rw [zero_add]
    unfold actualNHScreenSquareMeasure C
    rw [Measure.prod_restrict]
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs,R,
    show (Prod.fst : CubePoint→ℝ×ℝ)⁻¹' s=s×ˢ (univ : Set ℝ) from by ext; simp,
    Measure.prod_prod,V,mul_one]

theorem actualNH_screen_square_same_unit_fiber_integral
    (a b : ℝ) (f : (ℝ×ℝ)→ℝ) (h : Continuous f) :
    (∫ y : CubePoint,f y.1 ∂(cubeLebesgue.restrict (cubeCell a b 0 1)))=
      ∫ x,f x ∂actualNHScreenSquareMeasure a b := by
  have M := actualNH_screen_square_unit_fiber_preserves_projection a b
  have I := integral_map M.measurable.aemeasurable
    (show AEStronglyMeasurable f (Measure.map (Prod.fst : CubePoint→ℝ×ℝ)
      (cubeLebesgue.restrict (cubeCell a b 0 1))) from h.aestronglyMeasurable)
  rw [M.map_eq] at I
  exact I.symm

theorem actualNH_same_screen_square_strong_L2_subsequence
    (a b M G : ℝ) (Gp : 0≤G)
    (f fx fy : ℕ→ℝ→ℝ→ℝ)
    (cf : ∀ j,Continuous (fun y : ℝ×ℝ=>f j y.1 y.2))
    (cx : ∀ j,Continuous (fun y : ℝ×ℝ=>fx j y.1 y.2))
    (cy : ∀ j,Continuous (fun y : ℝ×ℝ=>fy j y.1 y.2))
    (dx : ∀ j x y,HasDerivAt (fun t=>f j t y) (fx j x y) x)
    (dy : ∀ j x y,HasDerivAt (fun t=>f j x t) (fy j x y) y)
    (u : ℕ→RealL2 (actualNHScreenSquareMeasure a b))
    (repr : ∀ j,(fun y=>u j y)=ᵐ[actualNHScreenSquareMeasure a b]
      (fun y=>f j y.1 y.2))
    (hb : ∀ j,‖u j‖≤M)
    (grad : ∀ j,
      (∫ x,(fx j x.1 x.2)^2 ∂actualNHScreenSquareMeasure a b)+
      (∫ x,(fy j x.1 x.2)^2 ∂actualNHScreenSquareMeasure a b)≤G) :
    ∃ z : RealL2 (actualNHScreenSquareMeasure a b),∃ j : ℕ→ℕ,
      StrictMono j ∧ Tendsto (u∘j) atTop (𝓝 z) := by
  let P := actualNH_screen_square_unit_fiber_preserves_projection a b
  let L : RealL2 (actualNHScreenSquareMeasure a b) →ₗᵢ[ℝ]
      RealL2 (cubeLebesgue.restrict (cubeCell a b 0 1)) :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.fst P
  let v := fun j=>L (u j)
  have R (j : ℕ) : (fun y=>v j y)=ᵐ[cubeLebesgue.restrict (cubeCell a b 0 1)]
      (fun y=>f j y.1.1 y.1.2) :=
    (Lp.coeFn_compMeasurePreserving (u j) P).trans (P.quasiMeasurePreserving.ae_eq_comp (repr j))
  have grad' (j : ℕ) :
      (∫ y in cubeCell a b 0 1,(fx j y.1.1 y.1.2)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a b 0 1,(fy j y.1.1 y.1.2)^2 ∂cubeLebesgue)+
      (∫ _y in cubeCell a b 0 1,((0:ℝ)^2) ∂cubeLebesgue)≤G := by
    rw [actualNH_screen_square_same_unit_fiber_integral a b (fun x=>(fx j x.1 x.2)^2) ((cx j).pow 2),
      actualNH_screen_square_same_unit_fiber_integral a b (fun x=>(fy j x.1 x.2)^2) ((cy j).pow 2)]
    simpa only [zero_pow (by decide : (2:ℕ)≠0),integral_zero,add_zero] using grad j
  obtain ⟨z,j,J,V⟩ := actual_full_cube_strong_scalar_subsequence a b 0 1 zero_lt_one M G Gp
    (fun j x y _=>f j x y) (fun j x y _=>fx j x y) (fun j x y _=>fy j x y) (fun _ _ _ _=>0)
    (fun j=>(cf j).comp continuous_fst) (fun j=>(cx j).comp continuous_fst)
    (fun j=>(cy j).comp continuous_fst) (fun _=>continuous_const)
    (fun j x y _=>dx j x y) (fun j x y _=>dy j x y) (fun j x y z=>hasDerivAt_const z (f j x y))
    v R (fun i=> (L.norm_map (u i)).trans_le (hb i)) grad'
  have cl : IsClosed (range L) := L.isometry.isClosedEmbedding.isClosed_range
  obtain ⟨w,rfl⟩ := cl.mem_of_tendsto V (Eventually.of_forall (fun i=>⟨u (j i),rfl⟩))
  have LV : Tendsto ((⇑L) ∘ (u ∘ j)) atTop (𝓝 (L w)) := V
  exact ⟨w,j,J,L.isometry.tendsto_nhds_iff.mpr LV⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_screen_square_unit_fiber_preserves_projection
#print axioms EMClassification.Tod4.actualNH_screen_square_same_unit_fiber_integral
#print axioms EMClassification.Tod4.actualNH_same_screen_square_strong_L2_subsequence