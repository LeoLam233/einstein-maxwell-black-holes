import TOD4_CORNER_ACTUAL_S1_SIGNED_PROPER_STOKES_R4

/-! One genuine oriented inverse far branch fixes the reference
value of the signed test. The volume in the source manifold is
the original atlas volume; its density cancels exactly. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOriginalProjection_single_positive_far_branch_signed_integral
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (p : M) (U : Set SpaceModel) (UOpen : IsOpen U) (f : SpaceModel→ℝ) (F : Continuous f)
    (near : P ⁻¹' U ⊆ (A.chart p).source)
    (inj : InjOn P (P ⁻¹' U)) (onto : U ⊆ P '' (P ⁻¹' U))
    (outside : ∀ y∉U,f y=0)
    (cont : Continuous P)
    (positive : ∀ y∈(A.chart p) '' (P ⁻¹' U),
      0<(actualSpatialJacobian (actualOriginalProjectionWriting A P p) y).det) :
    (∫ x,actualOriginalProjectionGlobalSignedScalar A P f x ∂A.volume)=∫ y,f y := by
  let e := A.chart p
  let M₀ := P ⁻¹' U
  let Y := e '' M₀
  let Q := actualOriginalProjectionWriting A P p
  let D := actualOriginalProjectionGlobalSignedScalar A P f
  have Mopen : IsOpen M₀ := UOpen.preimage cont
  have EY : Y=e.target∩e.symm ⁻¹' M₀ := by
    ext y
    constructor
    · rintro ⟨a,A',rfl⟩
      exact ⟨e.map_source (near A'),by change e.symm (e a)∈M₀; rwa [e.left_inv (near A')]⟩
    · rintro ⟨Y',A'⟩
      exact ⟨e.symm y,A',e.right_inv Y'⟩
  have Yopen : IsOpen Y := EY.symm ▸ e.symm.continuousOn.isOpen_inter_preimage e.open_target Mopen
  have Ysub : Y⊆e.target := by
    rintro _ ⟨z,Z,rfl⟩
    exact e.map_source (near Z)
  have DC := actualOriginalProjection_same_global_signed_scalar_continuous A P C sg f F
  have off : ∀ x∉M₀,D x=0 := by
    intro x X
    have E : actualOriginalProjectionWriting A P x (A.chart x x)=P x := by
      unfold actualOriginalProjectionWriting
      rw [Function.comp_apply,(A.chart x).left_inv (A.memSource x)]
    unfold D actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
    rw [E,outside _ X,mul_zero,zero_div]
  have d : M₀.indicator D=D := by
    funext x
    by_cases X : x∈M₀
    · exact indicator_of_mem X D
    · rw [indicator_of_notMem X,off x X]
  have φ : EqOn (fun y=>actualHorizontalChartDensity (A.metric p) y*D (e.symm y))
      (fun y=>(actualSpatialJacobian Q y).det*f (Q y)) Y := by
    intro y V
    have z := actualOriginalProjection_same_global_scalar_chart A P C sg f p y (Ysub V)
    change D (e.symm y)=actualOriginalSignedPiolaScalar (A.metric p) Q f y at z
    change actualHorizontalChartDensity (A.metric p) y*D (e.symm y)=(actualSpatialJacobian Q y).det*f (Q y)
    rw [z,actualOriginalSignedPiolaScalar]
    have N : actualHorizontalChartDensity (A.metric p) y≠0 :=
      (Real.sqrt_pos.2 (A.metricPositive p y (Ysub V))).ne'
    field_simp [N]
  have Qinj : InjOn Q Y := by
    rintro _ ⟨a,Av,rfl⟩ _ ⟨b,Bv,rfl⟩ E
    change P (e.symm (e a))=P (e.symm (e b)) at E
    rw [e.left_inv (near Av),e.left_inv (near Bv)] at E
    rw [inj Av Bv E]
  have Qsurj : Q '' Y=U := by
    ext y
    constructor
    · rintro ⟨_,⟨a,A',rfl⟩,rfl⟩
      change P (e.symm (e a))∈U
      rwa [e.left_inv (near A')]
    · intro V
      obtain ⟨a,S,E⟩ := onto V
      exact ⟨e a,⟨a,S,rfl⟩,by change P (e.symm (e a))=y; rwa [e.left_inv (near S)]⟩
  have J (x : SpaceModel) (X : x∈Y) :
      HasFDerivWithinAt Q (fderiv ℝ Q x) Y x :=
    (((C p x (Ysub X)).contDiffAt (e.open_target.mem_nhds (Ysub X))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have E := (rayFlux_chart_area_change volume Yopen.measurableSet J Qinj f).2
  rw [Qsurj] at E
  calc
    _=(∫ x in M₀,D x ∂A.volume) := by rw [←integral_indicator Mopen.measurableSet,d]
    _=(∫ y in Y,actualHorizontalChartDensity (A.metric p) y*D (e.symm y)) :=
      A.volume_chart_integral p Mopen.measurableSet near D DC.measurable
    _=(∫ y in Y,(actualSpatialJacobian Q y).det*f (Q y)) :=
      setIntegral_congr_fun Yopen.measurableSet φ
    _=(∫ y in Y,|(fderiv ℝ Q y).det| * f (Q y)) := by
      apply setIntegral_congr_fun Yopen.measurableSet
      intro y Y'
      have Jdet : (actualSpatialJacobian Q y).det=(fderiv ℝ Q y).det := actual_spatial_transfer_det _
      change (actualSpatialJacobian Q y).det*f (Q y)=|(fderiv ℝ Q y).det| * f (Q y)
      rw [←Jdet,abs_of_pos (positive y Y')]
    _=(∫ y in U,f y) := E.symm
    _=(∫ y,f y) := by
      rw [←integral_indicator UOpen.measurableSet]
      congr 1
      funext y
      by_cases T : y∈U
      · exact indicator_of_mem T f
      · rw [indicator_of_notMem T,outside y T]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_single_positive_far_branch_signed_integral
