import integration_tod3.SpinActualTheSamePhysicalCompactRoomGramAndTwoFormsGiveItsNativeInwardMaxwellBookR2
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRaise

/-! The original finite reflecting room supplies the inward weak Dirac
fields and the zero normal trace at the *same* seam.  Its actual two
forms and stationary covector give the smooth vector extension.  The
unrotated four physical mixed rows on the seam then force the normal
trace of that very extension to vanish, without a new extension or
division by the vanishing Killing lapse. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix Tod4 RestHarmonic SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000

/-! The one Gram raising and mixed-flux theorem used here are the
canonical physical declarations already used by the finite double.
The covector and its bilinear curvature are only read on the literal
native axes; no second rank metric or face normal is defined. -/
private theorem writtenTrueFaceZero
    (B : ChartBilinear) (T : SpaceTimeModel) (D lam κ : ℝ) (Dp : 0<D)
    (den : 1+lam*B T T≠0) (sym : ∀ u v,B u v=B v u)
    (J : SpaceModel→L[ℝ]SpaceTimeModel) (ℓ : SpaceModel→L[ℝ]ℝ)
    (T₀ : SpaceModel) (tread : T=J T₀) (seam : ℓ T₀=0)
    (F : Ix4→ChartBilinear) (c : Ix4→ℝ) (b : Tangent) (Ω : SpinRealMatrix) :
    let R := actualNativeFiniteFaceRankMetric B T D lam
    let h := actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))
    let L := (actualNativeFiniteFaceTangentialRank B T lam).comp J
    let S := ℓ.ker.map J.toLinearMap
    (∀ w : SpaceModel,w≠0→0<R (J w) (J w)) →
    (∀ i : Ix3,b i=κ*R T (J (endUnitAxis i))) →
    (∀ i j : Ix3,Ω i j=∑ k : Ix4,c k*F k (L (endUnitAxis i)) (L (endUnitAxis j))) →
    (∀ k n v,(∀ u∈S,B n u=0)→v∈S→F k n v=0) →
    ℓ (WithLp.toLp 2 (h⁻¹ *ᵥ (Ω *ᵥ (h⁻¹ *ᵥ b))))=0 := by
  intro R h L S pos cov form mixed
  have symR : ∀ u v,R u v=R v u :=
    actual_native_the_same_finite_face_rank_metric_is_symmetric B T D lam sym
  have pd (u : Tangent) (neq : u≠0) : 0<spinPhysicalQuadratic h u := by
    let v : SpaceModel := WithLp.toLp 2 u
    have hv : v≠0 := fun hz=>neq (congrArg (fun x : SpaceModel=>x.ofLp) hz)
    exact (pos v hv).trans_eq
      (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J v)
  let β : SpaceModel→L[ℝ]ℝ := κ • (R T).comp J
  let X := actualNativeFiniteFaceRaisedHeight R J β
  have βon : (fun i : Ix3=>β (endUnitAxis i))=b := by
    funext i
    change κ * R T (J (endUnitAxis i))=b i
    exact (cov i).symm
  have xread : X=WithLp.toLp 2 (h⁻¹ *ᵥ b) := by
    change WithLp.toLp 2 (h⁻¹ *ᵥ (fun i : Ix3=>β (endUnitAxis i)))=_
    rw [βon]
  let curvatureCovector : SpaceModel→L[ℝ]ℝ := ∑ k : Ix4,c k • (((F k).flip (L X)).comp L)
  let Z := actualNativeFiniteFaceRaisedHeight R J curvatureCovector
  have curvatureCovectorap (v : SpaceModel) : curvatureCovector v=∑ k : Ix4,c k*F k (L v) (L X) := by
    simp only [curvatureCovector,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
  have curvatureCovectoron : (fun i : Ix3=>curvatureCovector (endUnitAxis i))=Ω *ᵥ X.ofLp := by
    funext i
    change curvatureCovector (endUnitAxis i)=∑ j : Ix3,Ω i j*X j
    calc
      _=∑ k : Ix4,c k*F k (L (endUnitAxis i)) (L (∑ j : Ix3,X j • endUnitAxis j)) := by
        rw [sum_smul_endUnitAxis,curvatureCovectorap]
      _=_ := by
        simp only [form,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
  have zread : Z=WithLp.toLp 2 (h⁻¹ *ᵥ (Ω *ᵥ (h⁻¹ *ᵥ b))) := by
    change WithLp.toLp 2 (h⁻¹ *ᵥ (fun i : Ix3=>curvatureCovector (endUnitAxis i)))=_
    rw [curvatureCovectoron,xread]
  rw [←zread]
  refine actual_native_the_real_fixed_original_face_height_pays_its_zero_Z_normal_flux_using_the_same_raised_Gram_covector_and_no_extra_gradient_data
    B T D lam κ Dp den sym J ℓ T₀ X Z tread seam F c pos ?_ ?_ mixed
  · intro v
    exact actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents
      R J β symR pd v
  · intro v
    exact (actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents
      R J curvatureCovector symR pd v).trans (curvatureCovectorap v)


variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem the_same_actual_finite_reflecting_room_constructs_its_original_inward_seed_and_zero_seam_trace_using_the_canonical_physical_Gram
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t s : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wp : A.chart p p∈W) (Wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (Ts : ContDiffOn ℝ ∞ T₀ W)
    (B Ω : SpatialCov2) (b : SpaceModel→Tangent) (ε : ℝ)
    (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (Ωs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) W)
    (bs : ∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) W)
    (Balt : ∀y∈W,∀i j,B y i j= -B y j i) :
    let C := A.restrictOpen U Uo
    let h := A.metric p
    let x := A.chart p p
    let ℓ := fderiv ℝ (s∘(A.chart p).symm) x
    let ZE := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ ((h y)⁻¹ *ᵥ b y))
    (∀ u : U,∀ y,y∈(C.chart u).target→
      let F := A.transition u.val p
      let L := actualSpatialJacobian F y
      (A.chart u.val).symm y∈(A.chart p).source→F y∈W→
      let k := C.metric u y
      T₀ (F y)=t ((C.chart u).symm y).val ∧
      (∃ ε₀ : ℝ,ε₀*L.det=ε*|L.det| ∧
        ∀ i,E.vector u y i=ε₀*restActualSpatialCyclicDensity (L.transpose*B (F y)*L) i/
          actualHorizontalChartDensity (C.metric u) y) ∧
      (Z.vector u y).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω (F y)*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b (F y))))) →
    (p∉U → t p=0 ∧ T₀ x=0 ∧
      ∃ (g : ChartBilinear) (T : SpaceTimeModel) (D lam κ : ℝ)
        (J : SpaceModel→L[ℝ]SpaceTimeModel) (v₀ : SpaceModel)
        (G : Ix4→ChartBilinear) (c : Ix4→ℝ),
        let M₀ := actualNativeFiniteFaceRankMetric g T D lam
        let L := (actualNativeFiniteFaceTangentialRank g T lam).comp J
        let S := ℓ.ker.map J.toLinearMap
        0<D ∧ 1+lam*g T T≠0 ∧ (∀a b,g a b=g b a) ∧ T=J v₀ ∧ ℓ v₀=0 ∧
        h x=actualNativeFiniteFaceGram M₀ (fun i=>J (endUnitAxis i)) ∧
        (∀ v : SpaceModel,v≠0→0<M₀ (J v) (J v)) ∧
        (∀i,b x i=κ*M₀ T (J (endUnitAxis i))) ∧
        (∀i j,Ω x i j=∑ k : Ix4,c k*G k (L (endUnitAxis i)) (L (endUnitAxis j))) ∧
        (∀k n v,(∀u∈S,g n u=0)→v∈S→G k n v=0)) →
    ∃ seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p,
      seed.W=W ∧ seed.t₀=T₀ ∧ seed.Z₀=ZE ∧
      (p∉U→t p=0 ∧ seed.t₀ x=t p ∧ ℓ (WithLp.toLp 2 (seed.Z₀ x))=0) := by
  intro C h x ℓ ZE registered face
  obtain ⟨seed,sw,sT,_sE,sZ⟩:=
    actual_spin_the_same_registered_compact_Gram_shift_and_original_two_forms_build_their_two_true_inward_vectors_in_one_physical_room
      U Uo t E Z p W Wo Wp Wt T₀ Ts B Ω b ε Bs Ωs bs Balt registered
  refine ⟨seed,sw,sT,sZ,?_⟩
  intro out
  obtain ⟨tz,Tz,g,T,D,lam,κ,J,v₀,G,c,Dp,den,sym,Tread,seam,gram,pos,cov,form,mix⟩:=face out
  refine ⟨tz,?_ ,?_⟩
  · rw [sT,Tz,tz]
  · rw [sZ]
    change ℓ (WithLp.toLp 2 ((h x)⁻¹ *ᵥ (Ω x *ᵥ ((h x)⁻¹ *ᵥ b x))))=0
    rw [gram]
    exact writtenTrueFaceZero
      g T D lam κ Dp den sym J ℓ v₀ Tread seam G c (b x) (Ω x) pos cov form mix

#print axioms the_same_actual_finite_reflecting_room_constructs_its_original_inward_seed_and_zero_seam_trace_using_the_canonical_physical_Gram
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin

