import C30RTod5TheTrueScaledAmbientRowsAndItsOwnThirdHeightJetPayTheEntireSameInducedScalarCurvatureR3

namespace EMClassification.Tod4
open Set Filter Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryTransform
open EMClassification.Tod3.StationaryRicci EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- Two actual ambient jets restrict to two jets on the same immersed graph.
All terms use the true graph coordinate columns; the second term is the
time component of the differentiated native graph column. -/
private theorem physical_restriction_jet
    (f : SpaceTimeModel → ℝ) (u : SpaceModel → ℝ)
    (O : Set SpaceModel) (U : Set SpaceTimeModel) (Oo : IsOpen O) (Uo : IsOpen U)
    (uS : ContDiffOn ℝ ∞ u O) (fS : ContDiffOn ℝ ∞ f U)
    (map : MapsTo (actualGraphTiltedRepackImmersion u) O U)
    (x : SpaceModel) (X : x∈O) (d e : Ix3) :
    let φ := actualGraphTiltedRepackImmersion u
    let L := actualAxisRepack.symm.toContinuousLinearMap
    let p := fun i y=>normCutSpatialPartial u y i
    let v := fun i=>L (p i x,endUnitAxis i)
    normCutSpatialPartial (f ∘ φ) x d=fderiv ℝ f (φ x) (v d) ∧
    fderiv ℝ (fun y=>normCutSpatialPartial (f ∘ φ) y d) x (endUnitAxis e)=
      ((fderiv ℝ (fderiv ℝ f) (φ x)) (v e)) (v d)+
        fderiv ℝ f (φ x) (L (normCutSpatialPartial (p d) x e,0)) := by
  intro φ L p v
  let V : SpaceModel → SpaceTimeModel := fun y=>L (p d y,endUnitAxis d)
  have φs : ContDiffOn ℝ ∞ φ O :=
    (L.contDiff.comp_contDiffOn (uS.prodMk contDiffOn_id))
  have Dφ {y : SpaceModel} (Y : y∈O) : DifferentiableAt ℝ φ y :=
    (φs.contDiffAt (Oo.mem_nhds Y)).differentiableAt (by simp)
  have Du {y : SpaceModel} (Y : y∈O) : DifferentiableAt ℝ u y :=
    (uS.contDiffAt (Oo.mem_nhds Y)).differentiableAt (by simp)
  have f1 {y : SpaceModel} (Y : y∈O) : DifferentiableAt ℝ f (φ y) :=
    (fS.contDiffAt (Uo.mem_nhds (map Y))).differentiableAt (by simp)
  have j1 {y : SpaceModel} (Y : y∈O) (i : Ix3) :
      normCutSpatialPartial (f∘φ) y i=fderiv ℝ f (φ y) (L (p i y,endUnitAxis i)) := by
    change fderiv ℝ (f∘φ) y (endUnitAxis i)=_
    rw [((f1 Y).hasFDerivAt.comp y (Dφ Y).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    rw [actualGraph_same_tilted_repack_immersion_true_differential u y (endUnitAxis i) (Du Y)]
    rfl
  refine ⟨j1 X d,?_⟩
  have germ : (fun y=>normCutSpatialPartial (f ∘ φ) y d) =ᶠ[𝓝 x]
      fun y=>fderiv ℝ f (φ y) (V y) := by
    filter_upwards [Oo.mem_nhds X] with y Y
    exact j1 Y d
  rw [germ.fderiv_eq]
  have f1s : ContDiffOn ℝ ∞ (fderiv ℝ f) U := fS.fderiv_of_isOpen Uo (by simp)
  have f2 : DifferentiableAt ℝ (fderiv ℝ f) (φ x) :=
    (f1s.contDiffAt (Uo.mem_nhds (map X))).differentiableAt (by simp)
  have A : HasFDerivAt (fun y=>fderiv ℝ f (φ y))
      ((fderiv ℝ (fderiv ℝ f) (φ x)).comp (fderiv ℝ φ x)) x :=
    f2.hasFDerivAt.comp x (Dφ X).hasFDerivAt
  have ps : ContDiffOn ℝ ∞ (p d) O :=
    (uS.fderiv_of_isOpen Oo (by simp)).clm_apply contDiffOn_const
  have pd : DifferentiableAt ℝ (p d) x :=
    (ps.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
  let Ld : SpaceModel →L[ℝ] (ℝ × SpaceModel) :=
    (fderiv ℝ (p d) x).prod (0 : SpaceModel →L[ℝ] SpaceModel)
  have B : HasFDerivAt V (L.comp Ld) x := by
    exact L.hasFDerivAt.comp x
      (pd.hasFDerivAt.prodMk (hasFDerivAt_const (c:=endUnitAxis d) x))
  rw [(A.clm_apply B).fderiv]
  have v0 : fderiv ℝ φ x (endUnitAxis e)=v e :=
    actualGraph_same_tilted_repack_immersion_true_differential u x (endUnitAxis e) (Du X)
  change fderiv ℝ f (φ x) (L (normCutSpatialPartial (p d) x e,0)) +
      ((fderiv ℝ (fderiv ℝ f) (φ x)) (fderiv ℝ φ x (endUnitAxis e))) (v d)=_
  rw [v0,add_comm]

/-- In the original scaled graph room the ambient metric jets are supplied
before composing with the graph. The original third height jet and positive
pressure then give a bound on the true intrinsic scalar curvature. -/
theorem c30rTod5_the_same_actual_scaled_metric_and_its_uncomposed_room_jets_control_the_true_intrinsic_graph_scalar
    (G : Cov2) (u : SpaceModel → ℝ) (O : Set SpaceModel) (U : Set SpaceTimeModel)
    (Oo : IsOpen O) (Uo : IsOpen U)
    (uS : ContDiffOn ℝ ∞ u O)
    (Gsmooth : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (map : MapsTo (actualGraphTiltedRepackImmersion u) O U)
    (C L S p₀ : ℝ) (Cp : 0≤C) (Lp : 0≤L) (Sp : 0≤S) (pP : 0<p₀)
    (Gjets : ∀ z∈U,∀ i j,
      let f := fun w=>G w i j
      |f z|≤C ∧ ‖fderiv ℝ f z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ f) z‖≤C)
    (pJ : ∀ x∈O,∀ i,
      let f := fun y=>normCutSpatialPartial u y i
      |f x|≤L ∧ (∀ d,|normCutSpatialPartial f x d|≤L) ∧
       ∀ d e,|fderiv ℝ (fun y=>normCutSpatialPartial f y d) x (endUnitAxis e)|≤L)
    (ambient : ∀ x∈O,
      let g := G (actualGraphTiltedRepackImmersion u x)
      IsUnit g.det ∧ g.transpose=g ∧ (∀ i j,|g⁻¹ i j|≤S) ∧
        p₀≤ -((actualFillingGraphShearedMetric g (fun i=>normCutSpatialPartial u x i))⁻¹) 0 0)
    (positive : ∀ x∈O,∀ v : Tangent,v≠0→
      0<spinPhysicalQuadratic (c30rTod5NativeScaledInducedMetric G u x) v) :
    ∃ K≥0,∀ x∈O,|actualNativeFullScalarCurvature (c30rTod5NativeScaledInducedMetric G u) x|≤K := by
  let φ := actualGraphTiltedRepackImmersion u
  let J := actualAxisRepack.symm.toContinuousLinearMap
  let A := L+∑ d : Ix3,‖endUnitAxis d‖
  let B := ‖J‖*A
  let E := ‖J‖*L
  have A0 : 0≤A := add_nonneg Lp (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have B0 : 0≤B := mul_nonneg (norm_nonneg _) A0
  have E0 : 0≤E := mul_nonneg (norm_nonneg _) Lp
  let M := C + C*B + (C*B*B+C*E)
  have M0 : 0≤M := by dsimp only [M]; positivity
  have φs : ContDiffOn ℝ ∞ φ O :=
    J.contDiff.comp_contDiffOn (uS.prodMk contDiffOn_id)
  have gS (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>G (φ x) i j) O :=
    (Gsmooth i j).comp φs map
  have gJ (x : SpaceModel) (X : x∈O) (i j : Ix4) :
      let f := fun y=>G (φ y) i j
      |f x|≤M ∧ (∀ d,|normCutSpatialPartial f x d|≤M) ∧
       ∀ d e,|fderiv ℝ (fun y=>normCutSpatialPartial f y d) x (endUnitAxis e)|≤M := by
    intro g
    let f := fun z=>G z i j
    obtain ⟨val,df,ddf⟩ := Gjets (φ x) (map X) i j
    let V (d : Ix3) := J (normCutSpatialPartial u x d,endUnitAxis d)
    have vb (d : Ix3) : ‖V d‖≤B := by
      refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖(normCutSpatialPartial u x d,endUnitAxis d)‖≤A
      rw [Prod.norm_def]
      apply max_le
      · rw [Real.norm_eq_abs]
        exact (pJ x X d).1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>norm_nonneg _))
      · have e₀ : ‖endUnitAxis d‖≤∑ k : Ix3,‖endUnitAxis k‖ :=
          Finset.single_le_sum (f:=fun k : Ix3=>‖endUnitAxis k‖)
            (fun k _=>norm_nonneg _) (Finset.mem_univ d)
        exact e₀.trans (le_add_of_nonneg_left Lp)
    have we (d e : Ix3) :
        ‖J (normCutSpatialPartial (fun y=>normCutSpatialPartial u y d) x e,0)‖≤E := by
      refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
      exact (pJ x X d).2.1 e
    refine ⟨val.trans ?_,?_,?_⟩
    · have hB := mul_nonneg Cp B0
      have hBB := mul_nonneg hB B0
      have hE := mul_nonneg Cp E0
      dsimp only [M]
      linarith only [hB,hBB,hE]
    · intro d
      have r := (physical_restriction_jet f u O U Oo Uo uS (Gsmooth i j) map x X d d).1
      change |normCutSpatialPartial (f ∘ φ) x d|≤M
      rw [r,←Real.norm_eq_abs]
      have b := (fderiv ℝ f (φ x)).le_opNorm (V d)
      have s : ‖fderiv ℝ f (φ x)‖*‖V d‖≤C*B :=
        mul_le_mul df (vb d) (norm_nonneg _) Cp
      have hBB := mul_nonneg (mul_nonneg Cp B0) B0
      have hE := mul_nonneg Cp E0
      exact (b.trans s).trans (by dsimp only [M]; linarith only [Cp,hBB,hE])
    · intro d e
      let W := J (normCutSpatialPartial (fun y=>normCutSpatialPartial u y d) x e,0)
      have r := (physical_restriction_jet f u O U Oo Uo uS (Gsmooth i j) map x X d e).2
      change |fderiv ℝ (fun y=>normCutSpatialPartial (f ∘ φ) y d) x (endUnitAxis e)|≤M
      rw [r,←Real.norm_eq_abs]
      change ‖((fderiv ℝ (fderiv ℝ f) (φ x)) (V e)) (V d)+fderiv ℝ f (φ x) W‖≤M
      have T₁ : ‖(fderiv ℝ (fderiv ℝ f) (φ x)) (V e)‖≤C*B :=
        ((fderiv ℝ (fderiv ℝ f) (φ x)).le_opNorm (V e)).trans
          (mul_le_mul ddf (vb e) (norm_nonneg _) Cp)
      have T₂ : ‖((fderiv ℝ (fderiv ℝ f) (φ x)) (V e)) (V d)‖≤C*B*B :=
        (((fderiv ℝ (fderiv ℝ f) (φ x)) (V e)).le_opNorm (V d)).trans
          (mul_le_mul T₁ (vb d) (norm_nonneg _) (mul_nonneg Cp B0))
      have F : ‖fderiv ℝ f (φ x) W‖≤C*E :=
        ((fderiv ℝ f (φ x)).le_opNorm W).trans
          (mul_le_mul df (we d e) (norm_nonneg _) Cp)
      exact ((norm_add_le _ _).trans (add_le_add T₂ F)).trans
        (by dsimp only [M]; linarith only [Cp,mul_nonneg Cp B0])
  exact c30rTod5_the_actual_native_scaled_spacetime_and_its_same_height_pay_the_whole_original_graph_scalar_curvature
    G u O Oo uS M L S p₀ M0 Lp Sp pP gS gJ pJ ambient positive

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_scaled_metric_and_its_uncomposed_room_jets_control_the_true_intrinsic_graph_scalar