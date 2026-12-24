import TOD4_GRAPH_H2_DIFFERENCE_QUOTIENT_ENERGY_R3

/-! A common Hölder bound upgrades genuine dense directional limits
to limits of the whole punctured family. No mesh subsequence or
assumption that the original graph was continuously differentiable. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_dense_uniform_modulus_produces_limits
    {T X : Type*} [PseudoMetricSpace X] (l : Filter T) [l.NeBot]
    (w : T→X→ℝ) (U : Set X) (M : ℝ→ℝ)
    (hModulus : ∀ᶠ t in l, ∀ x∈U,∀ y∈U,dist (w t x) (w t y)≤M (dist x y))
    (hClose : ∀ x∈U,∀ ε>0,∃ y∈U,M (dist x y)<ε ∧ ∃ q,Tendsto (fun t=>w t y) l (𝓝 q)) :
    ∃ v : X→ℝ, (∀ x∈U,Tendsto (fun t=>w t x) l (𝓝 (v x))) ∧
      ∀ x∈U,∀ y∈U,dist (v x) (v y)≤M (dist x y) := by
  have ex (x : U) : ∃ q,Tendsto (fun t=>w t x.val) l (𝓝 q) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨y,hy,hSmall,q,hq⟩ := hClose x.val x.property (ε/4) (by positivity)
    let J : Set T := {t|dist (w t y) q<ε/4 ∧ dist (w t (x:X)) (w t y)<ε/4}
    have hJ : ∀ᶠ t in l,t∈J := by
      filter_upwards [hModulus,Metric.tendsto_nhds.mp hq (ε/4) (by positivity)] with t ht k
      exact ⟨k,(ht x.val x.property y hy).trans_lt hSmall⟩
    refine ⟨(fun t=>w t (x:X)) '' J,?_,?_⟩
    · change ∀ᶠ t in l,w t x.val∈(fun b=>w b x.val) '' J
      exact hJ.mono (fun t ht=>⟨t,ht,rfl⟩)
    · rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
      have X₁ := dist_triangle (w t x.val) (w t y) q
      have X₂ := dist_triangle (w s x.val) (w s y) q
      have X₃ := dist_triangle (w t x.val) q (w s x.val)
      rw [dist_comm q] at X₃
      exact X₃.trans_lt (by linarith only [X₁,X₂,ht.1,ht.2,hs.1,hs.2])
  classical
  choose q hq using ex
  let v := fun x=>if hx : x∈U then q ⟨x,hx⟩ else 0
  have hV (x : X) (hx : x∈U) : Tendsto (fun t=>w t x) l (𝓝 (v x)) := by
    simpa [v,hx] using hq ⟨x,hx⟩
  refine ⟨v,hV,?_⟩
  intro x hx y hy
  exact le_of_tendsto ((hV x hx).dist (hV y hy)) (hModulus.mono (fun t ht=>ht x hx y hy))

theorem actualGraph_directional_limit_reads_same_graph
    (u : SpaceModel→ℝ) (x e : SpaceModel) (L : ℝ)
    (hl : Tendsto (fun t=>actualGraphDifferenceQuotient u e t x) (𝓝[≠] (0:ℝ)) (𝓝 L)) :
    HasDerivAt (fun t : ℝ=>u (x+t • e)) L 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hE : slope (fun t : ℝ=>u (x+t • e)) 0 =
      fun t=>actualGraphDifferenceQuotient u e t x := by
    funext t
    rw [slope_def_field,sub_zero,zero_smul,add_zero]
    rfl
  rwa [hE]

theorem actualGraph_directional_limit_exists_at_differentiable
    (u : SpaceModel→ℝ) (x e : SpaceModel) (hu : DifferentiableAt ℝ u x) :
    Tendsto (fun t=>actualGraphDifferenceQuotient u e t x) (𝓝[≠] (0:ℝ))
      (𝓝 (fderiv ℝ u x e)) := by
  let J : ℝ→L[ℝ]SpaceModel := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hJ : HasFDerivAt (fun t : ℝ=>x+t • e) J (0:ℝ) :=
    J.hasFDerivAt.const_add x
  have hU : HasFDerivAt u (fderiv ℝ u x) (x+(0:ℝ) • e) := by
    simpa only [zero_smul,add_zero] using hu.hasFDerivAt
  have K : HasFDerivAt (u ∘ fun t : ℝ=>x+t • e) ((fderiv ℝ u x).comp J) (0:ℝ) :=
    HasFDerivAt.comp (g:=u) (f:=fun t : ℝ=>x+t • e) (0:ℝ) hU hJ
  have D : HasDerivAt (fun t : ℝ=>u (x+t • e)) (fderiv ℝ u x e) 0 := by
    simpa only [ContinuousLinearMap.comp_apply,J,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,one_smul,Function.comp_def] using K.hasDerivAt
  have hE : slope (fun t : ℝ=>u (x+t • e)) 0=
      fun t=>actualGraphDifferenceQuotient u e t x := by
    funext t
    rw [slope_def_field,sub_zero,zero_smul,add_zero]
    rfl
  rw [←hE]
  exact hasDerivAt_iff_tendsto_slope.mp D

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_dense_uniform_modulus_produces_limits
#print axioms EMClassification.Tod4.actualGraph_directional_limit_reads_same_graph
#print axioms EMClassification.Tod4.actualGraph_directional_limit_exists_at_differentiable