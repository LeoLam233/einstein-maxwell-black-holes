import C30RSeatHorizontalPhysicalFrame
import C30RSeatHorizontalSpacelike
import C30RSeatHorizontalC2Section
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- Native zero-parameter conclusion for one actual point of the open
section. Y=T here. The inequalities are written on the actual
measurement of the lifted, unit normal of the registered metric. -/
def c30rZeroMeasuredSectionAt (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (w:SpaceModel→ℝ) : Prop :=
  let b:=c30rModelCenter H p
  let z:=c30rHeightPoint w b
  let G:=c30rGSharpFromOriginal D Q p 0
  let y:=c30rSourceRoom D p z
  let ν:=mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope w) z)
  let A:=actualPhysicalD H Q.a Q.b Q.ψ 0 y
  let L:=c30rGlobalL Q 0 y
  let T:=H.T y
  let tangent:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  ∃ l:TVec y→L[ℝ]ℝ,C30RNativeRegisteredGauge Q 0 y l ∧
    let E:=originalHorizontalLift H.g y T l 1 A (c30rSourceLambda 0) (sharpQ (c30rSourceLambda 0) (c30rOriginalF H y))
    let g':=c30rLocalTransformedFiber Q 0 y l
    let n:=E (L^(-(1/3):ℝ) • ν)
    g' n n= -1 ∧ (∀ u:SpaceModel,g' n (E (tangent u))=0) ∧
    (∀ u:SpaceModel,u≠0→0<g' (E (tangent u)) (E (tangent u)) ∧ 0<H.g y (tangent u) (tangent u)) ∧
    0< -(g' T n) ∧ -(g' T n)≤c30rLocalMassRead 0 L

theorem c30rZeroEquationGivesOriginalMeasuredSection (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (w:SpaceModel→ℝ) (wd:DifferentiableAt ℝ w (c30rModelCenter H p))
    (hf:c30rOldKillingNormAtBase D p<1) (law:c30rZeroPhysicalGraphLaw D Q p w) : c30rZeroMeasuredSectionAt D Q p w := by
  let b:=c30rModelCenter H p
  let z:=c30rHeightPoint w b
  let y:=c30rSourceRoom D p z
  let G:=c30rGSharpFromOriginal D Q p 0
  let L:=c30rGlobalL Q 0 y
  let P:=stationaryGraphPressure G (c30rHeightSlope w) z
  let n₀:=stationaryGraphNormalCoord G (c30rHeightSlope w) z
  let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  obtain ⟨inside,norm⟩:=c30rGenuineHeightReadsOldNorm D p w
  have gap:c30rOriginalF H y<1:=norm.trans_lt hf
  obtain ⟨_,lp,_,hp,_,bound⟩:=law
  have sq:Real.sqrt (1-(0:ℝ)^2)=1:=by norm_num
  obtain ⟨l,reg,unit,orth,met,_,meas,positive⟩:=c30rTrueGraphRealizesHorizontalFrame D Q p 0 ⟨le_refl _,zero_lt_one⟩ w b wd inside gap hp
  simp only [sq,one_smul] at unit orth met meas positive
  have scale:c30rScaledPhysicalLapse 0 L P=L^(-(2/3):ℝ)*(-chartB G z n₀ (eAxis 0)):=by
    simpa only [sq,one_mul] using c30rScaledPhysicalLapse_is_pairing G _ z (c30rPhysicalSharp_symmetric D Q p 0 z)
      (c30rPressure_forces_metric_nonsingular G _ z hp) 0 L lp
  refine ⟨l,reg,unit,orth,?_,positive,meas.trans_le (scale.trans_le bound)⟩
  intro u non
  obtain ⟨sharp,old⟩:=c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents D Q p 0 ⟨le_refl _,zero_le_one⟩ w b wd inside gap hp u non
  rw [met]
  have eq:c30rGlobalSharpTensor Q 0 y (S u) (S u)=L^(-(2/3):ℝ)*c30rGlobalBaseTensor Q 0 y (S u) (S u):=by
    rw [c30rGlobalSharpIsSameBaseConformal];rfl
  have newpos:0<L^(-(2/3):ℝ)*c30rGlobalBaseTensor Q 0 y (S u) (S u):=lt_of_lt_of_eq sharp eq
  exact ⟨pos_of_mul_pos_right newpos (Real.rpow_pos_of_pos lp _).le,old⟩

theorem c30rSmoothOrbitHeightIsDifferentiableInItsOwnChart (H:ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (w:C30RBase H→ℝ),ContMDiff CutModel RModel ∞ w→∀ p,DifferentiableAt ℝ (c30rNativeHeight H w p) (c30rModelCenter H p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro w sm p
  let e:=extChartAt CutModel p
  have ins:e p∈e.target:=e.map_source (mem_extChartAt_source p)
  have inv:ContMDiffAt CutModel CutModel ∞ e.symm (e p):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ins)
  exact (contMDiffAt_iff_contDiffAt.mp (sm.contMDiffAt.comp (e p) inv)).differentiableAt (by simp)

#print axioms c30rZeroEquationGivesOriginalMeasuredSection
end
end EMClassification.Tod4
