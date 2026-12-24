import _native_ldh_flux_15.C30RSeatFluxNativeSpinObserverSamePhysicalJetInEitherHodgeHand

/-! The whole physical ADM Maxwell remainder is independent of the
two actual native coordinate hands. Both Maxwell vectors and the
differential of the same optical height are transformed, and the
point-dependent coframe rotation costs exactly nothing in the
quadratic norm. No asymptotic rotation or field on a copy is needed. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem same_actual_signed_error_dotProduct
    (W:SpaceModel≃L[ℝ]SpaceModel) (eps:Ix3→ℝ)
    (sgn:∀i,eps i=1 ∨ eps i= -1) (coords:∀y i,W y i=eps i*y i)
    (g h:SpatialCov2) (ℓ:SpaceModel→ℝ) (z v:SpaceModel)
    (dℓ:DifferentiableAt ℝ ℓ (W z))
    (sg:∀i j,g (W z) i j=g (W z) j i) (sh:∀i j,h z i j=h z j i)
    (pg:∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (W z)) x)
    (ph:∀x:Tangent,x≠0→0<spinPhysicalQuadratic (h z) x)
    (gram:g (W z)=(actualSpatialTransferMatrix W.toContinuousLinearMap).transpose*h z*
      actualSpatialTransferMatrix W.toContinuousLinearMap) :
    let q:=ℓ (W z) • (actualSpinCoframe (h z) *ᵥ v.ofLp)-actualNativeFrameD h (ℓ∘W) z
    let p:=ℓ (W z) • (actualSpinCoframe (g (W z)) *ᵥ (W.symm v).ofLp)-actualNativeFrameD g ℓ (W z)
    dotProduct q q=dotProduct p p := by
  intro q p
  let g₀:=g (W z)
  let h₀:=h z
  let B:=actualSpatialTransferMatrix W.toContinuousLinearMap
  let C:=actualSpinCoframe g₀
  let J:=actualSpinCoframe h₀
  let F:=actualSpinFrame g₀
  let H:=actualSpinFrame h₀
  obtain ⟨_,_,ax,bas⟩:=actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns W eps sgn coords
  have b : B=Matrix.diagonal eps := bas
  have s₂ (i:Ix3):eps i*eps i=1 := by rcases sgn i with s|s <;> rw [s] <;> norm_num
  have bt:B.transpose=B:=by rw [b,Matrix.diagonal_transpose]
  have b₂:B*B=1:=by
    rw [b,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases a:i=j
    · subst j; simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,s₂]
    · simp [Matrix.diagonal_apply,a,Matrix.one_apply]
  have gg:g₀=B.transpose*h₀*B:=gram
  let U:=J*B*F
  have fit : U.transpose*U=1 ∧ U*U.transpose=1 ∧ B*F=H*U :=
    each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad
      h₀ g₀ B sh ph sg pg gg
  have fc:F*C=1:=(actual_spin_coframe_dual_exact g₀ sg pg).2
  have frame : U*C=J*B := by unfold U;rw [Matrix.mul_assoc (J*B),fc,Matrix.mul_one]
  have cols (v:Tangent):J *ᵥ (B *ᵥ v)=U *ᵥ (C *ᵥ v) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,frame]
  have cot : F.transpose*B.transpose=U.transpose*H.transpose := by
    rw [←Matrix.transpose_mul,←Matrix.transpose_mul,fit.2.2]
  let d : Tangent:=fun i=>normCutSpatialPartial ℓ (W z) i
  let dn : Tangent:=fun i=>normCutSpatialPartial (ℓ∘W) z i
  have dchange : dn=B.transpose *ᵥ d := by
    rw [bt,b]
    funext i
    have c' := (dℓ.hasFDerivAt.comp z W.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (ℓ∘W) z=(fderiv ℝ ℓ (W z)).comp W.toContinuousLinearMap at c'
    unfold dn d normCutSpatialPartial
    rw [c']
    change (fderiv ℝ ℓ (W z)) (W (endUnitAxis i))=_
    rw [ax i,map_smul,smul_eq_mul]
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_three]
  have moved : B *ᵥ (W.symm v).ofLp=v.ofLp :=
    (actual_spatial_transfer_vector _ _).trans (congrArg (fun x:SpaceModel=>x.ofLp) (W.apply_symm_apply v))
  have field : U.transpose *ᵥ (J *ᵥ v.ofLp)=C *ᵥ (W.symm v).ofLp := by
    rw [←moved,cols,Matrix.mulVec_mulVec,fit.1,Matrix.one_mulVec]
  have deriv : U.transpose *ᵥ (H.transpose *ᵥ dn)=F.transpose *ᵥ d := by
    rw [dchange,Matrix.mulVec_mulVec,←cot,Matrix.mulVec_mulVec,Matrix.mul_assoc,bt,b₂,Matrix.mul_one]
  have vec:U.transpose *ᵥ q=p:=by
    change U.transpose *ᵥ (ℓ (W z) • (J *ᵥ v.ofLp)-H.transpose *ᵥ dn)=
      ℓ (W z) • (C *ᵥ (W.symm v).ofLp)-F.transpose *ᵥ d
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,field,deriv]
  have dot :
      dotProduct q (U.transpose.transpose *ᵥ (U.transpose *ᵥ q))=
        dotProduct (U.transpose *ᵥ q) (U.transpose *ᵥ q) := by
    rw [Matrix.dotProduct_transpose_mulVec]
  have unchanged : U.transpose.transpose *ᵥ (U.transpose *ᵥ q)=q := by
    rw [Matrix.transpose_transpose,Matrix.mulVec_mulVec,fit.2.1,Matrix.one_mulVec]
  rw [unchanged,vec] at dot
  exact dot

variable {X Y:Type*} [TopologicalSpace X] {A:ActualSpatialMetricAtlas X}
  {t R₀:X→ℝ} {E Z:RestActualSpatialDivergenceField A}

theorem actual_the_entire_original_Maxwell_error_transports_to_the_native_Hodge_chart_with_no_new_vector_estimate
    (G:ActualUnreflectedPhysicalPairedGeometry t R₀ E Z)
    (k:OpenPartialHomeomorph X SpaceModel) (a:X)
    (W:SpaceModel≃L[ℝ]SpaceModel) (eps:Ix3→ℝ)
    (sgn:∀i,eps i=1 ∨ eps i= -1) (coords:∀y i,W y i=eps i*y i)
    (sub:k.source⊆(A.chart a).source) (read:∀x∈k.source,A.chart a x=W (k x))
    (hs:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (hp:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (ℓ:SpaceModel→ℝ) (s:ℝ) (z:Y→SpaceModel) (f:Filter Y)
    (dom:∀ᶠx in f,W (z x)∈k.target ∧ DifferentiableAt ℝ ℓ (W (z x))) :
    let g:=originalSelectedHarmonicMetric A k
    let eraw:=fun y=>actualSpinCoframe (g y) *ᵥ (W.symm (E.vector a (W y))).ofLp
    let zraw:=fun y=>actualSpinCoframe (g y) *ᵥ (W.symm (Z.vector a (W y))).ofLp
    Tendsto (fun x=>ℓ (W (z x)) • (eraw (W (z x))-(s/2) • zraw (W (z x)))-
      actualNativeFrameD g ℓ (W (z x))) f (𝓝 0) →
    Tendsto (fun x=>ℓ (W (z x)) • (actualSpinCoframe (A.metric a (z x)) *ᵥ
      (E.vector a (z x)-(s/2) • Z.vector a (z x)).ofLp)-
      actualNativeFrameD (A.metric a) (ℓ∘W) (z x)) f (𝓝 0) := by
  intro g eraw zraw old
  let raw := fun x=> ℓ (W (z x)) • (eraw (W (z x))-(s/2) • zraw (W (z x)))-
    actualNativeFrameD g ℓ (W (z x))
  let v := fun y=>E.vector a y-(s/2) • Z.vector a y
  let dst := fun x=>ℓ (W (z x)) • (actualSpinCoframe (A.metric a (z x)) *ᵥ (v (z x)).ofLp)-
    actualNativeFrameD (A.metric a) (ℓ∘W) (z x)
  have w := (actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns W eps sgn coords).2.1
  have quad:∀ᶠ x in f,dotProduct (raw x) (raw x)=dotProduct (dst x) (dst x):=by
    filter_upwards [dom] with x hx
    have ry : A.chart a (k.symm (W (z x)))=z x := by
      rw [read _ (k.map_target hx.1),k.right_inv hx.1,w]
    have ht : z x∈(A.chart a).target := ry ▸ (A.chart a).map_source (sub (k.map_target hx.1))
    obtain ⟨m,sy,po,_⟩:=the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
      G k a W sub read (W (z x)) hx.1 hs hp
    rw [w] at m
    have ee : eraw (W (z x))-(s/2) • zraw (W (z x))=
        actualSpinCoframe (g (W (z x))) *ᵥ (W.symm (v (z x))).ofLp := by
      change (actualSpinCoframe (g (W (z x))) *ᵥ (W.symm (E.vector a (W (W (z x))))).ofLp)-
        (s/2) • (actualSpinCoframe (g (W (z x))) *ᵥ (W.symm (Z.vector a (W (W (z x))))).ofLp)=_
      rw [w]
      unfold v
      rw [map_sub,map_smul]
      change _=actualSpinCoframe (g (W (z x))) *ᵥ
        ((W.symm (E.vector a (z x))).ofLp-(s/2) • (W.symm (Z.vector a (z x))).ofLp)
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
    have r := same_actual_signed_error_dotProduct W eps sgn coords g (A.metric a) ℓ (z x) (v (z x)) hx.2
      sy (hs a _ ht) po (hp a _ ht) m
    unfold raw
    rw [ee]
    exact r.symm
  have one (i:Ix3):Tendsto (fun x=>raw x i*raw x i) f (𝓝 0):=by
    have p : Tendsto (fun x=>raw x i) f (𝓝 0):=tendsto_pi_nhds.mp old i
    simpa only [zero_mul] using p.mul p
  have dotO:Tendsto (fun x=>dotProduct (raw x) (raw x)) f (𝓝 0):=by
    simpa only [dotProduct,Fin.sum_univ_three,add_assoc,zero_add,add_zero] using
      ((one 0).add (one 1)).add (one 2)
  have dotN := dotO.congr' quad
  have lim : Tendsto (fun x=>Real.sqrt (dotProduct (dst x) (dst x))) f (𝓝 0) := by
    have t : Tendsto (Real.sqrt ∘ (fun x=>dotProduct (dst x) (dst x))) f (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp dotN
    rw [Real.sqrt_zero] at t
    exact t.congr' (Eventually.of_forall fun _=>rfl)
  change Tendsto dst f (𝓝 0)
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun x=>dst x i) f (𝓝 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun x=>abs_nonneg _))
  apply Eventually.of_forall
  intro x
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,pow_two]
  exact Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>dst x j*dst x j)
    (fun j _=>mul_self_nonneg (dst x j)) (Finset.mem_univ i)

#print axioms actual_the_entire_original_Maxwell_error_transports_to_the_native_Hodge_chart_with_no_new_vector_estimate
end
end EMClassification.Tod3.C30RSeatFlux
