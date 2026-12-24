import C30RTod5TheOriginalLogCutDepthsGiveTheExactThreePhysicalRatioBandsAndOneFixedRetainedCausalCoreR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- Repackaging a signed short chart is not a change of physical
units: its radial leg is scaled by the reciprocal gap, while the
positive physical radius is a separate coefficient. At deep
original points the normalized clipping is inactive, so the
unrounded cap radius is the actual original harmonic or inner one. -/
theorem c30rTod5_the_native_gap_exactly_reads_the_true_cap_radius_and_its_signed_unrounded_radial_differential
    {Q I:Type*}[TopologicalSpace Q][Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(outer:I→Bool)(b c:I→ℝ)
    (late:∀i,b i+1+Real.log 8<c i)
    (φ:I→ℝ→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(v:I→ℝ)
    (r:∀i,StrictAnti (φ i) ∧ φ i (c i)=0 ∧ φ i (b i)=1 ∧
      (p i).source=Ioi (b i) ∧ ∀x,p i x=φ i x)
    (price:∀i x,let ε:ℝ:=if outer i then 1 else -1; p i x=v i*(Real.exp (ε*x)-Real.exp (ε*c i)))
    (X:C30RTod5SamePhysicalCutRadius e c φ):
    let g:=fun i=>(c30rTod5PhysicalDepthGap (outer i) (c i) (b i))⁻¹
    let eps:=fun i=>c30rTod5OriginalRatioScale (outer i) (c i)
    (∀i,0<g i ∧ 0<eps i ∧ |v i|=g i ∧
      g i*(if outer i then 5*eps i/2 else eps i)<1) ∧
    ∀i (q:c30rTod5SameOriginalCut e c),
      q.val∈(e i).source→b i<(e i q.val).1→
      let z:=(e i q.val).1
      let d:=X.radius q.val
      d=φ i z ∧ d/g i=c30rTod5PhysicalDepthGap (outer i) (c i) z ∧
      (if outer i then 3*eps i-d/g i else eps i/4+d/g i)=c30rTod5PhysicalDepthRadius (outer i) z ∧
      0<(if outer i then 3*eps i-d/g i else eps i/4+d/g i) ∧
      fderiv ℝ (fun l:ℝ=>l/g i) d (1:ℝ)=(g i)⁻¹ :=by
  intro g eps
  have H(i:I):=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
    (outer i) (b i) (b i+1) (c i) (lt_add_one _) (late i)
  have change(i:I):|v i|=g i ∧ ∀x,φ i x=g i*c30rTod5PhysicalDepthGap (outer i) (c i) x:=by
    apply (H i).2.2.2.2.2.2.2.2.2.2 (φ i) (v i) (r i).2.2.1
    intro x
    exact ((r i).2.2.2.2 x).symm.trans (price i x)
  refine ⟨(fun i=>⟨(H i).2.1,(H i).1,(change i).1,
    ((H i).2.2.2.2.2.2.2.2.1).trans ((H i).2.2.2.2.2.2.2.2.2.1)⟩),?_⟩
  intro i q Q B z d
  have C:z≤c i:=le_of_not_gt (fun h=>q.property (mem_iUnion.mpr ⟨i,Q,h⟩))
  have F₀:0≤φ i z:=((r i).2.1).symm.le.trans ((r i).1.antitone C)
  have F₁:φ i z≤1:=((r i).1.antitone B.le).trans_eq (r i).2.2.1
  have Xd:d=φ i z:=by
    change X.radius q.val=φ i ((e i q.val).1)
    rw [X.exactClippedRadius i q.val Q,max_eq_right F₀,min_eq_right F₁]
  have Gp:0<g i:=(H i).2.1
  have D:d/g i=c30rTod5PhysicalDepthGap (outer i) (c i) z:=by
    rw [Xd,(change i).2 z]
    field_simp [Gp.ne']
  have E:(if outer i then 3*eps i-d/g i else eps i/4+d/g i)=c30rTod5PhysicalDepthRadius (outer i) z:=by
    rw [D]
    dsimp only [eps]
    cases h:outer i <;> simp [h,c30rTod5OriginalRatioScale,c30rTod5PhysicalDepthRadius,c30rTod5PhysicalDepthGap] <;> ring
  have P:0<c30rTod5PhysicalDepthRadius (outer i) z:=by
    cases h:outer i <;> simp only [h,c30rTod5PhysicalDepthRadius,Bool.false_eq_true,↓reduceIte] <;> exact Real.exp_pos _
  have lD:HasDerivAt (fun l:ℝ=>l/g i) (1/g i) d:=(hasDerivAt_id d).div_const _
  refine ⟨Xd,D,E,E.symm ▸ P,?_⟩
  rw [←deriv, lD.deriv,one_div]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_gap_exactly_reads_the_true_cap_radius_and_its_signed_unrounded_radial_differential
