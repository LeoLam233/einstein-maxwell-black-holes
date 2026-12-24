import C30RTod5OneActualOrientedQuotientRadialSliceFixesTheHandednessOfAllItsOwnOriginalAngularChartsR3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_PRODUCT_INDUCES_ITS_TRUE_QUOTIENT_ORIENTATION_IN_EVERY_ACTUAL_FROM_AND_TO_CHART_WITHOUT_ASSUMING_ANY_SPATIAL_METRIC_OR_FINAL_MAXIMAL_SECTION_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₃" => ℝ×E₂
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "I₃" => 𝓘(ℝ,X₃)

private theorem angularDetRead (A : E₂→L[ℝ]E₂) :
    (c30rTod5NativeAngularJacobian A).det=LinearMap.det A.toLinearMap := by
  let B : Module.Basis (Fin 2) ℝ E₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have readBasis (j : Fin 2) : B j=knActualAngularAxis j := by
    ext l
    simp [B,knActualAngularAxis,EuclideanSpace.single_apply,eq_comm]
  have h : c30rTod5NativeAngularJacobian A=LinearMap.toMatrix B B A.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,readBasis]
    simp [c30rTod5NativeAngularJacobian,B]
  rw [h,LinearMap.det_toMatrix]

private theorem angularOverlapIsInvertible
    {C : Type*} [TopologicalSpace C]
    (e f : OpenPartialHomeomorph C E₂) (z : E₂)
    (ze : z∈e.target) (xf : e.symm z∈f.source)
    (A B : E₂→L[ℝ]E₂)
    (a : HasFDerivAt (f∘e.symm) A z)
    (b : HasFDerivAt (e∘f.symm) B (f (e.symm z))) :
    LinearMap.det A.toLinearMap≠0 := by
  have src : ∀ᶠ u in 𝓝 z,e.symm u∈f.source :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ze)).eventually
      (f.open_source.mem_nhds xf)
  have near : (e∘f.symm)∘(f∘e.symm)=ᶠ[𝓝 z] id := by
    filter_upwards [src,e.open_target.eventually_mem ze] with u U V
    change e (f.symm (f (e.symm u)))=u
    rw [f.left_inv U,e.right_inv V]
  have h : B.comp A=ContinuousLinearMap.id ℝ E₂ :=
    ((b.comp z a).congr_of_eventuallyEq near.symm).unique (hasFDerivAt_id z)
  have d : LinearMap.det B.toLinearMap*LinearMap.det A.toLinearMap=1 := by
    rw [←LinearMap.det_comp]
    have H := congrArg (fun K : E₂→L[ℝ]E₂=>LinearMap.det K.toLinearMap) h
    change LinearMap.det (B.toLinearMap.comp A.toLinearMap)=LinearMap.det (LinearMap.id : E₂→ₗ[ℝ]E₂) at H
    simpa only [LinearMap.det_id] using H
  intro a₀
  rw [a₀,mul_zero] at d
  norm_num at d

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [TopologicalSpace C] [ChartedSpace (ℝ×ℝ) C]
  [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]

/-- Orient only the actual physical angular rooms. Use the original stationary
orientation on \(Q\), at one radius of the very same counted end, and remove
the fixed change of spatial columns by conjugation. -/
theorem c30rTod5_the_smooth_counted_physical_log_collar_induces_the_compatible_native_angular_handedness
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (L : X₃≃L[ℝ]SpaceModel) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let I := 𝓘(ℝ,ℝ×ℝ)
    let A := RModel.prod I
    ∀ (G : OpenPartialHomeomorph Q (ℝ×C)) (a : ℝ),
    G.target=Ioi a×ˢ(univ : Set C) →
    ContMDiffOn CutModel A ∞ G G.source →
    ContMDiffOn A CutModel ∞ G.symm G.target →
    ∀ (e : C→OpenPartialHomeomorph C E₂),
    (∀i,i∈(e i).source) → (∀i,IsPreconnected (e i).target) →
    (∀i,ContMDiffOn I I₂ ∞ (e i) (e i).source) →
    (∀i,ContMDiffOn I₂ I ∞ (e i).symm (e i).target) →
    ∃ ε : C→ℝ,(∀ i,ε i=1∨ε i= -1) ∧ ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
      0<ε i*(c30rTod5NativeAngularJacobian (fderiv ℝ (e j∘(e i).symm) z)).det*ε j := by
  intro Q
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro I A G a gt gf gb e eo ec ef eb
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  let x (i : C) := (OpenPartialHomeomorph.refl ℝ).prod (e i)
  let c (i : C) : OpenPartialHomeomorph Q SpaceModel := (G.trans (x i)).trans l
  have lc : ContMDiff I₃ NativeSpaceModel ∞ (L : X₃→SpaceModel) :=
    contMDiff_iff_contDiff.mpr L.contDiff
  have lb : ContMDiff NativeSpaceModel I₃ ∞ (L.symm : SpaceModel→X₃) :=
    contMDiff_iff_contDiff.mpr L.symm.contDiff
  have sf (i : C) : ContMDiffOn CutModel NativeSpaceModel ∞ (c i) (c i).source := by
    intro q h
    have hG : q∈G.source := h.1.1
    have he : (G q).2∈(e i).source := h.1.2.2
    have g := gf.contMDiffAt (G.open_source.mem_nhds hG)
    have a₁ : ContMDiffAt CutModel RModel ∞ (fun w:Q=>(G w).1) q := g.fst
    have a₂ : ContMDiffAt CutModel I ∞ (fun w:Q=>(G w).2) q := g.snd
    have f := (ef i).contMDiffAt ((e i).open_source.mem_nhds he)
    have k : ContMDiffAt CutModel I₃ ∞ (fun w:Q=>((G w).1,e i (G w).2)) q :=
      a₁.prodMk_space (f.comp q a₂)
    exact (lc.contMDiffAt.comp q k).contMDiffWithinAt
  have sb (i : C) : ContMDiffOn NativeSpaceModel CutModel ∞ (c i).symm (c i).target := by
    intro z h
    let w := L.symm z
    have hz : w.2∈(e i).target := h.2.1.2
    have hG : (w.1,(e i).symm w.2)∈G.target := h.2.2
    have u₁ : ContMDiffAt NativeSpaceModel RModel ∞ (fun u:SpaceModel=>(L.symm u).1) z :=
      contMDiffAt_iff_contDiffAt.mpr (((ContinuousLinearMap.fst ℝ ℝ E₂).comp L.symm.toContinuousLinearMap).contDiff.contDiffAt)
    have u₂ : ContMDiffAt NativeSpaceModel I₂ ∞ (fun u:SpaceModel=>(L.symm u).2) z :=
      contMDiffAt_iff_contDiffAt.mpr (((ContinuousLinearMap.snd ℝ ℝ E₂).comp L.symm.toContinuousLinearMap).contDiff.contDiffAt)
    have v : ContMDiffAt NativeSpaceModel A ∞ (fun u:SpaceModel=>((L.symm u).1,(e i).symm (L.symm u).2)) z :=
      u₁.prodMk (((eb i).contMDiffAt ((e i).open_target.mem_nhds hz)).comp z u₂)
    exact ((gb.contMDiffAt (G.open_target.mem_nhds hG)).comp z v).contMDiffWithinAt
  let u := fun q : Q=>(D.product (0,q)).val
  let σ := fun i : C=>restMassActualNativeSectionPointSign H D.orientation (u∘(c i).symm)
  have reg (i : C) := EMClassification.Tod3.RestHarmonic.ClassificationInput.actualOriginalOrbit_an_arbitrary_pair_of_genuine_receiving_charts_has_the_orientation_of_the_same_original_stationary_product_and_same_spacetime_sign H D (c i) (sf i) (sb i)
  let ρ := a+1
  have deep : a<ρ := by dsimp only [ρ]; linarith
  let W : E₂→SpaceModel := fun z=>L (ρ,z)
  have wc : Continuous W := L.continuous.comp (continuous_const.prodMk continuous_id)
  have target (i : C) (z : E₂) (Z : z∈(e i).target) : W z∈(c i).target := by
    have hG : (ρ,(e i).symm z)∈G.target := by rw [gt];exact ⟨deep,mem_univ _⟩
    change W z∈l.target ∧ L.symm (W z)∈(G.trans (x i)).target
    rw [show L.symm (W z)=(ρ,z) from L.symm_apply_apply _]
    exact ⟨mem_univ _,⟨⟨mem_univ _,Z⟩,hG⟩⟩
  let ε := fun i=>σ i (W (e i i))
  have unit (i : C) : ε i*ε i=1 :=
    ((reg i).1 (W (e i i)) (target i _ ((e i).map_source (eo i)))).1
  have fix (i : C) (z : E₂) (Z : z∈(e i).target) : σ i (W z)=ε i := by
    have loc : IsLocallyConstant (fun x : ↥(e i).target=>σ i (W x.val)) := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro x
      exact (wc.comp continuous_subtype_val).continuousAt.eventually ((reg i).1 (W x.val) (target i _ x.property)).2
    letI : PreconnectedSpace ↥(e i).target := isPreconnected_iff_preconnectedSpace.mp (ec i)
    exact loc.apply_eq_of_preconnectedSpace ⟨z,Z⟩ ⟨e i i,(e i).map_source (eo i)⟩
  refine ⟨ε,fun i=>?_,?_⟩
  · have h := unit i
    have zero : (ε i-1)*(ε i+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp zero with q|q
    · left;linarith
    · right;linarith
  · intro i j z Z Y
    let f : E₂→E₂ := e j∘(e i).symm
    let f' : E₂→E₂ := e i∘(e j).symm
    let y := f z
    have yT : y∈(e j).target := (e j).map_source Y
    have yB : (e j).symm y=(e i).symm z := (e j).left_inv Y
    have f₁ : DifferentiableAt ℝ f z :=
      (((ef j).contMDiffAt ((e j).open_source.mem_nhds Y)).comp z ((eb i).contMDiffAt ((e i).open_target.mem_nhds Z))).contDiffAt.differentiableAt (by simp)
    have yi : (e j).symm y∈(e i).source := by rw [yB]; exact (e i).map_target Z
    have f₂ : DifferentiableAt ℝ f' y :=
      (((ef i).contMDiffAt ((e i).open_source.mem_nhds yi)).comp y ((eb j).contMDiffAt ((e j).open_target.mem_nhds yT))).contDiffAt.differentiableAt (by simp)
    let J := fderiv ℝ f z
    have jn : LinearMap.det J.toLinearMap≠0 :=
      angularOverlapIsInvertible (e i) (e j) z Z Y J _ f₁.hasFDerivAt f₂.hasFDerivAt
    let B : X₃→L[ℝ]X₃ := (ContinuousLinearMap.id ℝ ℝ).prodMap J
    let Z₀ : X₃ := (ρ,z)
    let K : SpaceModel→L[ℝ]SpaceModel := L.toContinuousLinearMap.comp (B.comp L.symm.toContinuousLinearMap)
    let prodRead : X₃→X₃ := Prod.map id f
    have dF : HasFDerivAt prodRead B Z₀ := HasFDerivAt.prodMap Z₀ (hasFDerivAt_id ρ) f₁.hasFDerivAt
    have dr : HasFDerivAt ((L : X₃→SpaceModel)∘prodRead∘(L.symm : SpaceModel→X₃)) K (W z) := by
      have D : HasFDerivAt prodRead B (L.symm (W z)) := by
        rw [show L.symm (W z)=Z₀ from L.symm_apply_apply _]
        exact dF
      exact L.hasFDerivAt.comp (W z) (D.comp (W z) L.symm.hasFDerivAt)
    have ct : W z∈(c i).target := target i z Z
    let q := (c i).symm (W z)
    have qi : q∈(c i).source := (c i).map_target ct
    have vq : G q=(ρ,(e i).symm z) := by
      have b : (ρ,(e i).symm z)∈G.target := by rw [gt];exact ⟨deep,mem_univ _⟩
      change G (G.symm ((L.symm (W z)).1,(e i).symm (L.symm (W z)).2))=_
      rw [show L.symm (W z)=(ρ,z) from L.symm_apply_apply _]
      exact G.right_inv b
    have qj : q∈(c j).source := by
      change (q∈G.source ∧ G q∈(x j).source) ∧ (x j) (G q)∈l.source
      exact ⟨⟨qi.1.1,by rw [vq];exact ⟨mem_univ _,Y⟩⟩,mem_univ _⟩
    have ci : c i q=W z := (c i).right_inv ct
    have cj : c j q=W y := by change L ((G q).1,e j (G q).2)=_;rw [vq];rfl
    have near : (c j)∘(c i).symm=ᶠ[𝓝 (W z)] (L : X₃→SpaceModel)∘prodRead∘(L.symm : SpaceModel→X₃) := by
      filter_upwards [(c i).open_target.eventually_mem ct] with v R
      have V : ((L.symm v).1,(e i).symm (L.symm v).2)∈G.target := R.2.2
      change L ((G (G.symm ((L.symm v).1,(e i).symm (L.symm v).2))).1,
        e j (G (G.symm ((L.symm v).1,(e i).symm (L.symm v).2))).2)
        =L ((L.symm v).1,e j ((e i).symm (L.symm v).2))
      rw [G.right_inv V]
    have der : fderiv ℝ ((c j)∘(c i).symm) (W z)=K := (dr.congr_of_eventuallyEq near).fderiv
    have dk : LinearMap.det K.toLinearMap=LinearMap.det J.toLinearMap := by
      let E := L.toLinearEquiv
      change LinearMap.det ((E : X₃→ₗ[ℝ]SpaceModel) ∘ₗ B.toLinearMap ∘ₗ (E.symm : SpaceModel→ₗ[ℝ]X₃))=_
      rw [LinearMap.det_conj B.toLinearMap E]
      change LinearMap.det ((LinearMap.id : ℝ→ₗ[ℝ]ℝ).prodMap J.toLinearMap)=_
      rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
    have eq := (reg i).2 (c j) (sf j) (sb j) q ⟨qi,qj⟩
    change σ i (c i q)*(actualSpatialJacobian (c j∘(c i).symm) (c i q)).det=
      σ j (c j q)*|(actualSpatialJacobian ((c j)∘(c i).symm) (c i q)).det| at eq
    rw [ci,cj,fix i z Z,fix j y yT,actualSpatialJacobian,actual_spatial_transfer_det,der] at eq
    change ε i*LinearMap.det K.toLinearMap=ε j*|LinearMap.det K.toLinearMap| at eq
    rw [dk] at eq
    change 0<ε i*(c30rTod5NativeAngularJacobian J).det*ε j
    rw [angularDetRead]
    have id : ε i*LinearMap.det J.toLinearMap*ε j=|LinearMap.det J.toLinearMap| := by
      calc
        _ = (ε j*ε j)*|LinearMap.det J.toLinearMap| := by rw [eq]; ring
        _ = _ := by rw [unit j,one_mul]
    rw [id]
    exact abs_pos.mpr jn

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_smooth_counted_physical_log_collar_induces_the_compatible_native_angular_handedness
