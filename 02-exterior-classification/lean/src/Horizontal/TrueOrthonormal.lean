import C30RSeatHorizontalAmbientShape
import C30RSeatHorizontalRankFrame
import C30RSeatHorizontalSpacelike
import integration_tod3.RestActualNativeGraphTrueQuadratic
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



open Tod3.SpinClifford
/-- A concretely oriented Cholesky frame for the true positive
horizontal Gram of any admitted original height. No spacelike-vector
or orthonormal-frame oracle is carried by the input. -/
theorem c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let C:=actualSpinCoframe h
    (∀u:Ix3→ℝ,u≠0→0<spinPhysicalQuadratic h u) ∧ 0<C.det ∧ C.transpose*C=h ∧ C⁻¹.transpose*h*C⁻¹=1 := by
  intro h C
  let map:=c30rLocalGraphInSpacetime D p w
  let y:=map b
  let L:=c30rGlobalL Q s y
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have sym(i j:Ix3):h i j=h j i:=congrArg (fun v:Matrix Ix3 Ix3 ℝ=>v j i) (c30rTrueHorizontalGramSymmetric D Q p s w b)
  have pos(u:Ix3→ℝ)(un:u≠0):0<spinPhysicalQuadratic h u:=by
    let v:SpaceModel:=WithLp.toLp 2 u
    have v0:v≠0:=fun d=>un (funext (fun i=>congrArg (fun z:SpaceModel=>z i) d))
    let U:=mfderiv CutModel STModel map b v
    have t:= (c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents D Q p s hs w b wd hz hf hp v v0).1
    change 0<c30rGlobalSharpTensor Q s y U U at t
    rw [c30rGlobalSharpIsSameBaseConformal Q s y] at t
    change 0<L^(-(2/3):ℝ)*c30rGlobalBaseTensor Q s y U U at t
    have pr:0<c30rGlobalBaseTensor Q s y U U:=pos_of_mul_pos_right t (Real.rpow_pos_of_pos lp _).le
    change 0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull map (c30rGlobalBaseTensor Q s) b) u
    rw [rest_mass_actual_native_gram_true_quadratic_reads_same_vector map (c30rGlobalBaseTensor Q s) b u]
    exact pr
  obtain ⟨gram,det⟩:=actual_spin_coframe_gram_positive h sym pos
  have inv:IsUnit C.det:=isUnit_iff_ne_zero.mpr det.ne'
  have trans:C⁻¹.transpose*C.transpose=1:=by rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv C inv,Matrix.transpose_one]
  refine ⟨pos,det,gram,?_⟩
  rw [←show C.transpose*C=h from gram,←Matrix.mul_assoc,trans,Matrix.one_mul,Matrix.mul_nonsing_inv C inv]

/-- Normalize the actual three horizontal lifts and the SAME n′ at
the point; both the ambient metric and its orientation are fixed by
this actual measured construction. -/
theorem c30rPhysicalNativeFourColumnsAreAnOrthonormalFrame
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:v (c30rHeightPoint w b) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) z
    let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let C:=(actualSpinCoframe (c30rTrueInducedHorizontalGram D Q p s w b))⁻¹
    let T:Ix4→SpaceTimeModel:=Fin.cases n (fun i=>∑j,C j i • E j)
    T 0=n ∧ ∀i j,chartB A z (T i) (T j)=normDFrame i j := by
  intro z A n E C T
  let h:=c30rTrueInducedHorizontalGram D Q p s w b
  have gram:C.transpose*h*C=1:=(c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame D Q p s hs w b wd hz hf hp).2.2.2
  obtain ⟨perp,pair,_⟩:=c30rMeasuredRankTrueHorizontalFrame D Q p s hs v w b wd hz hf norm hp
  change ∀i,chartB A z n (E i)=0 at perp
  change ∀i j,chartB A z (E i) (E j)=h i j at pair
  have unit:chartB A z n n= -1:=c30rMeasuredRankNormalUnitAt D Q p s hs v _ z hz hf norm hp
  have sym:=c30rJetMetricPairSym A z (c30rGaugeRankSym _ _ _ (c30rSourceMetricSym D p z))
  have zero (i:Ix3):chartB A z n (∑j,C j i • E j)=0:=by simp only [map_sum,map_smul,smul_eq_mul,perp,mul_zero,Finset.sum_const_zero]
  refine ⟨rfl,?_⟩;intro i j;refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · exact unit
  · exact zero j
  · change chartB A z (∑k,C k i • E k) n=0;rw [sym,zero]
  · change chartB A z (∑a,C a i • E a) (∑b,C b j • E b)=_
    calc
      _=(C.transpose*h*C) i j:=by
        have hsum (i j:Ix3): chartB A z (∑u,C u i • E u) (∑v,C v j • E v)=∑u,∑v,C u i*(C v j*h u v):=by
          rw [sym];simp only [map_sum,map_smul,smul_eq_mul];apply Finset.sum_congr rfl;intro u hu
          simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl;intro v hv;rw [sym (E v) (E u),pair]
        rw [hsum]
        simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,zero_add,add_zero]
        ring
      _=_:=by rw [gram];by_cases eq:i=j <;> simp [normDFrame,Matrix.diagonal_apply,normFrameSign,Matrix.one_apply,eq]

#print axioms c30rPhysicalNativeFourColumnsAreAnOrthonormalFrame
end
end EMClassification.Tod4





