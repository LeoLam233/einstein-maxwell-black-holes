import integration_tod3.RestActualOneEndLapseEnergy

/-! On the true spatial atlas, products of outer and inner end
cutoffs have precisely the sum of their individual differentiated
pairings. At a point only one closed end trigger can be active.
This avoids adding a spurious overlap or seam flux. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem RestActualSpatialDivergenceField.pairing_congr_at_physical_point
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (u v : M→ℝ) (x : M)
    (E : u=ᶠ[𝓝 x] v) : W.pairing u x=W.pairing v x := by
  let e := A.chart x
  have xs := A.memSource x
  have D : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have J := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xs))).tendsto
    rwa [e.left_inv xs] at J
  have J : (u ∘ e.symm)=ᶠ[𝓝 (e x)](v ∘ e.symm) := E.comp_tendsto D
  unfold RestActualSpatialDivergenceField.pairing
  rw [J.fderiv_eq]

theorem rest_mass_actual_finite_product_germ_one
    {M I : Type*} [TopologicalSpace M] (x : M) (u : I→M→ℝ) (s : Finset I)
    (E : ∀ i∈s,u i=ᶠ[𝓝 x](fun _=>(1:ℝ))) :
    (fun y=>∏ i∈s,u i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    have J := E i (Finset.mem_insert_self i s)
    have K := ih (fun j hj=>E j (Finset.mem_insert_of_mem hj))
    filter_upwards [J,K] with y jy ky
    change u i y=1 at jy
    change (∏ j∈s,u j y)=1 at ky
    change (∏ j∈insert i s,u j y)=1
    rw [Finset.prod_insert ni,jy,ky,one_mul]

theorem RestActualSpatialDivergenceField.pairing_product_of_disjoint_end_cuts
    {M I : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (u : I→M→ℝ) (s : Finset I)
    (C : I→Set M) (closed : ∀ i∈s,IsClosed (C i))
    (disj : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (outside : ∀ i∈s,∀ y∉C i,u i y=1) (x : M) :
    W.pairing (fun y=>∏ i∈s,u i y) x=∑ i∈s,W.pairing (u i) x := by
  classical
  have loc (i : I) (hi : i∈s) (hx : x∉C i) : u i=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
    have V : ∀ᶠ y in 𝓝 x,y∉C i := (closed i hi).isOpen_compl.mem_nhds hx
    exact V.mono (fun y hy=>outside i hi y hy)
  by_cases h : ∃ i∈s,x∈C i
  · obtain ⟨k,ks,kx⟩ := h
    have g (i : I) (is : i∈s.erase k) : u i=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
      obtain ⟨iN,iS⟩ := Finset.mem_erase.mp is
      exact loc i iS (fun iX=>Set.disjoint_left.mp (disj i iS k ks iN) iX kx)
    have T : (fun y=>∏ i∈s,u i y)=ᶠ[𝓝 x] u k := by
      filter_upwards [rest_mass_actual_finite_product_germ_one x u (s.erase k) g] with y hy
      change (∏ i∈s.erase k,u i y)=1 at hy
      rw [←Finset.insert_erase ks,Finset.prod_insert (Finset.notMem_erase k s),hy,mul_one]
    rw [W.pairing_congr_at_physical_point _ _ x T]
    rw [←Finset.insert_erase ks,Finset.sum_insert (Finset.notMem_erase k s)]
    rw [Finset.sum_eq_zero (fun i hi=>W.pairing_zero_of_locally_constant (u i) x 1 (g i hi)),add_zero]
  · have g (i : I) (is : i∈s) : u i=ᶠ[𝓝 x](fun _=>(1:ℝ)) :=
      loc i is (fun hx=>h ⟨i,is,hx⟩)
    rw [W.pairing_zero_of_locally_constant _ x 1 (rest_mass_actual_finite_product_germ_one x u s g)]
    exact (Finset.sum_eq_zero (fun i hi=>W.pairing_zero_of_locally_constant (u i) x 1 (g i hi))).symm

#print axioms RestActualSpatialDivergenceField.pairing_congr_at_physical_point
#print axioms rest_mass_actual_finite_product_germ_one
#print axioms RestActualSpatialDivergenceField.pairing_product_of_disjoint_end_cuts
end
end EMClassification.Tod3.RestHarmonic
