import C30RSeatSpin.OriginalPhysicalTheActualSignedFiniteMaterialProductSuppliesItsOwnConvexCrossingChartAndBothExactCoordinatesR2

/-! Normalize only the signed topological height coordinate, not the
actual regular normal chart. The very same angular product reads the
unscaled signed radius, so its positive value is precisely the
original Rindler graph's regular spatial coordinate. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_exact_signed_material_product_admits_its_actual_unscaled_reflection_chart_on_each_open_convex_angular_foot
    {X Y E F:Type*}[TopologicalSpace X][TopologicalSpace Y]
    [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (V:Set X)(vo:IsOpen V)(a:ℝ)(ap:0<a)(p:Y)
    (J:V≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (T:F≃L[ℝ](ℝ×E)):
    ∃J₀:V≃ₜY×Ioo (-a) a,
      (∀q:V,(J₀ q).1=(J q).1 ∧ (J₀ q).2.val=2*a*(J q).2.val) ∧
      ∀(θ:OpenPartialHomeomorph Y E)(cv:Convex ℝ θ.target),
      ∃K:OpenPartialHomeomorph X F,
        (∀x,x∈K.source↔∃hx:x∈V,(J ⟨x,hx⟩).1∈θ.source) ∧
        K.target=T ⁻¹' (Ioo (-a) a×ˢθ.target) ∧ Convex ℝ K.target ∧
        (∀q:V,T (K q.val)=(2*a*(J q).2.val,θ (J q).1)) ∧
        (∀y∈θ.source,∀t:Ioo (-a) a,K.symm (T.symm (t.val,θ y))=(J₀.symm (y,t)).val) ∧
        ∀(ρ:X≃ₜX)(keep:∀q:V,ρ q.val∈V),
        (∀q:V,let r:V:=⟨ρ q.val,keep q⟩
          (J r).1=(J q).1 ∧ (J r).2.val= -(J q).2.val) →
        ∀x∈K.source,ρ x∈K.source ∧ T (K (ρ x))=(-(T (K x)).1,(T (K x)).2):=by
  have pp:0<2*a:=mul_pos (by norm_num) ap
  have down:(2*a)* (-(1/2:ℝ))= -a:=by ring
  have up:(2*a)* (1/2:ℝ)=a:=by ring
  let r : Ioo (-(1/2:ℝ)) (1/2) ≃ₜ Ioo (-a) a :=
    { toFun:=fun t=>⟨2*a*t.val,⟨down.symm.trans_lt (mul_lt_mul_of_pos_left t.property.1 pp),
        (mul_lt_mul_of_pos_left t.property.2 pp).trans_eq up⟩⟩
      invFun:=fun t=>⟨t.val/(2*a),⟨(lt_div_iff₀ pp).2 (by rw [mul_comm,down];exact t.property.1),
        (div_lt_iff₀ pp).2 (by rw [mul_comm,up];exact t.property.2)⟩⟩
      left_inv:=fun t=>Subtype.ext (by change (2*a*t.val)/(2*a)=t.val;field_simp [ne_of_gt pp])
      right_inv:=fun t=>Subtype.ext (by change (2*a)*(t.val/(2*a))=t.val;field_simp [ne_of_gt pp])
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  let J₀:=J.trans ((Homeomorph.refl Y).prodCongr r)
  have rd(q:V):(J₀ q).1=(J q).1 ∧ (J₀ q).2.val=2*a*(J q).2.val:=⟨rfl,rfl⟩
  refine ⟨J₀,rd,?_⟩
  intro θ cv
  obtain ⟨K,src,tar,conv,read,back,equiv⟩:=
    the_same_genuine_signed_finite_material_product_has_its_actual_open_convex_crossing_chart_with_literal_inversion_and_reflection
      V vo a ap p J₀ θ cv T
  refine ⟨K,?_,tar,conv,?_,back,?_⟩
  · intro x
    exact (src x).trans (exists_congr (fun hv=>by rw [(rd (⟨x,hv⟩:V)).1]))
  · intro q
    exact (read q).trans (Prod.ext (rd q).2 (congrArg θ (rd q).1))
  · intro ρ keep turn
    apply equiv ρ keep
    intro q
    let w:V:=⟨ρ q.val,keep q⟩
    change (J₀ w).1=(J₀ q).1 ∧ (J₀ w).2.val= -(J₀ q).2.val
    have old:(J w).1=(J q).1 ∧ (J w).2.val= -(J q).2.val:=turn q
    rw [(rd w).1,(rd q).1,(rd w).2,(rd q).2,old.2,mul_neg]
    exact ⟨old.1,rfl⟩

end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinEnd.C30RSeatSpin.c30rTod2_the_same_exact_signed_material_product_admits_its_actual_unscaled_reflection_chart_on_each_open_convex_angular_foot
