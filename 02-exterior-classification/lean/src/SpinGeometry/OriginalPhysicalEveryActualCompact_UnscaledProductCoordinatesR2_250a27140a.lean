import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedProductHasOneUnscaledRadiusForEveryActualConvexAngularChartR2
import C30RTod6TheSameFinalSignedPositiveRoomContainsOneTrueWholeProductWhoseUnscaledHyperbolicRadiusHasStrictDerivative
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3

/-! Keep each original angular reader and each genuine local signed
normal radius. One finite subcover of the original compact marks has
one smaller positive unscaled radius; the actual spatial coordinates
are the inverse of one literal product coordinate map. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Topology Metric TopologicalSpace
open Tod4 SpinClifford EMClassification.C30RSeatEnds EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R₀" => (ℝ×Ω)

theorem c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates:
    let T:=originalCylinderAxisCL
    (∀p:R₀,T.symm p=c30rTod6ActualRegularAngularPoint p) ∧
    (∀x:V,T x=(x 0,(x 1,x 2))) ∧
    ∀x:V,T (actualGraphFaceReflect x)=(-(T x).1,(T x).2):=by
  intro T
  refine ⟨?_,fun _=>rfl,?_⟩
  · intro p
    apply T.injective
    rw [T.apply_symm_apply]
    obtain ⟨r,y,z⟩:=p
    change (r,(y,z))=((c30rTod6ActualRegularAngularPoint (r,(y,z))) 0,((c30rTod6ActualRegularAngularPoint (r,(y,z))) 1,(c30rTod6ActualRegularAngularPoint (r,(y,z))) 2))
    simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]
  · intro x
    change (actualGraphFaceReflect x 0,(actualGraphFaceReflect x 1,actualGraphFaceReflect x 2))=
      (-(x 0),(x 1,x 2))
    simp [actualGraphFaceReflect_slot,actualGraphFaceSign]

theorem c30rTod2_the_same_compact_marked_angles_have_one_finite_original_chart_cover_and_one_common_smaller_positive_unscaled_radius
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y]
    (k:Y→OpenPartialHomeomorph Y Ω)(S:Y→Opens Ω)(a:Y→ℝ)
    (base:∀y:Y,y∈(k y).source)(inS:∀y:Y,k y y∈S y)(Tar:∀y:Y,(S y:Set Ω)⊆(k y).target)
    (ap:∀y:Y,0<a y)(A:ℝ)(Ap:0<A):
    let O:=fun y:Y=>(k y).source∩(k y) ⁻¹' (S y:Set Ω)
    (∀y:Y,IsOpen (O y) ∧ y∈O y) ∧
    ∃(J:Finset Y)(a₀:ℝ),0<a₀ ∧ a₀<A ∧ (∀y∈J,a₀<a y) ∧
      (∀y:Y,∃i∈J,y∈O i) ∧
      ∀i∈J,∀y∈O i,∀r∈Ioo (-a₀) a₀,r∈Ioo (-a i) (a i) ∧ k i y∈(k i).target ∧ k i y∈S i:=by
  classical
  intro O
  have oo(y:Y):IsOpen (O y):=
    (k y).continuousOn.isOpen_inter_preimage (k y).open_source (S y).isOpen
  have loc(y:Y):y∈O y:=⟨base y,inS y⟩
  have cov:(univ:Set Y)⊆⋃y:Y,O y:=fun y _=>mem_iUnion.mpr ⟨y,loc y⟩
  obtain ⟨J,Jcov⟩:=isCompact_univ.elim_finite_subcover O oo cov
  have every(F:Finset Y):∃r:ℝ,0<r ∧ r<A ∧ ∀i∈F,r<a i:=by
    refine Finset.induction_on F ?_ ?_
    · refine ⟨A/2,half_pos Ap,half_lt_self Ap,?_⟩
      intro i e
      simp at e
    · intro y f _ prev
      obtain ⟨r,rp,rA,rl⟩:=prev
      let s:=min r (a y/2)
      refine ⟨s,lt_min rp (half_pos (ap y)),(min_le_left _ _).trans_lt rA,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with eq|hf
      · subst i
        exact (min_le_right _ _).trans_lt (half_lt_self (ap y))
      · exact (min_le_left _ _).trans_lt (rl i hf)
  obtain ⟨a₀,p,b,h⟩:=every J
  refine ⟨fun y=>⟨oo y,loc y⟩,J,a₀,p,b,h,?_,?_⟩
  · intro y
    obtain ⟨i,hi⟩:=mem_iUnion.mp (Jcov (mem_univ y))
    obtain ⟨j,hj⟩:=mem_iUnion.mp hi
    exact ⟨i,j,hj⟩
  · intro i hi y hy r hr
    exact ⟨⟨(neg_lt_neg (h i hi)).trans hr.1,hr.2.trans (h i hi)⟩,Tar i hy.2,hy.2⟩

end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinEnd.C30RSeatSpin.c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates
#print axioms EMClassification.Tod3.SpinEnd.C30RSeatSpin.c30rTod2_the_same_compact_marked_angles_have_one_finite_original_chart_cover_and_one_common_smaller_positive_unscaled_radius