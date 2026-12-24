import C30RSeatHorizontalFullConormal
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem c30rTrueHeightConormalKillsActualTangent (w:SpaceModel→ℝ) (b u:SpaceModel) (wd:DifferentiableAt ℝ w b) :
    let z:=c30rHeightPoint w b
    let α:=actualFillingTimeGraphConormal (c30rHeightSlope w z)
    α ⬝ᵥ (fun i=>fderiv ℝ (c30rHeightPoint w) b u i)=0 := by
  intro z α
  let d:=fderiv ℝ w b
  have dv:fderiv ℝ (c30rHeightPoint w) b u=actualAxisRepack.symm (d u,u):=actualGraph_same_tilted_repack_immersion_true_differential w b u wd
  have time:(actualAxisRepack.symm (d u,u)) 0=d u:=rfl
  have space (i:Ix3):(actualAxisRepack.symm (d u,u)) i.succ=u i:=rfl
  have cols (i:Ix3):c30rHeightSlope w z i=d (endUnitAxis i):=by
    change fderiv ℝ w (actualAxisRepack (c30rHeightPoint w b)).2 _=_
    rw [c30rHeightPoint_spatial]
  have t:=congrArg d (sum_smul_endUnitAxis u)
  simp only [map_sum,map_smul,smul_eq_mul] at t
  rw [dv,dotProduct,Fin.sum_univ_succ]
  simp only [α,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,cols,time,space,one_mul,neg_mul,Finset.sum_neg_distrib]
  have t' : d u=∑ i,d (endUnitAxis i)*u i:=by simpa only [mul_comm] using t.symm
  exact sub_eq_zero.mpr t'

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

def c30rLocalGraphInSpacetime (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H) (w:SpaceModel→ℝ) (b:SpaceModel) : M :=
  c30rSourceRoom D p (c30rHeightPoint w b)

theorem c30rTrueStationaryGraphUnitNormal
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) :
    let z:=c30rHeightPoint w b
    let G:=c30rGSharpFromOriginal D Q p s
    let y:=c30rSourceRoom D p z
    let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
    let ν:=J (stationaryGraphNormalCoord G (c30rHeightSlope w) z)
    c30rGlobalSharpTensor Q s y ν ν= -1 ∧
    (∀ u:SpaceModel,c30rGlobalSharpTensor Q s y ν (mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b u)=0) ∧
    -c30rGlobalSharpTensor Q s y ν (H.T y)=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope w) z))⁻¹ := by
  intro z G y J ν
  let n:=stationaryGraphNormalCoord G (c30rHeightSlope w) z
  have gs:=c30rPhysicalSharp_symmetric D Q p s z
  obtain ⟨un,full⟩:=c30rEveryTangentReadsRaisedNormal G (c30rHeightSlope w) z gs hp
  have read (u v:SpaceTimeModel):chartB G z u v=c30rGlobalSharpTensor Q s y (J u) (J v):=c30rTrueSharpChartAllTangentRead D Q p s z hz u v
  have nr:c30rGlobalSharpTensor Q s y ν ν= -1:=(read n n).symm.trans un
  have clock:J (eAxis 0)=H.T y:=c30rSourceClockIsOriginal D p z hz
  have up:HasFDerivAt (c30rHeightPoint w) _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have d:=mfderiv_comp_apply (I:=CutModel) (I':=STModel) (I'':=STModel) b ((c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)) up.differentiableAt.mdifferentiableAt
  constructor
  · exact nr
  constructor
  · intro u
    let U:=fderiv ℝ (c30rHeightPoint w) b u
    have graph:mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b u=J U:=
      (d u).trans (congrArg (fun v:SpaceTimeModel=>J v) (DFunLike.congr_fun up.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv u))
    rw [graph,←read]
    exact (full U).trans (by rw [c30rTrueHeightConormalKillsActualTangent w b u wd,mul_zero])
  · rw [←clock,←read]
    exact c30rSharpMeasuredLapse G _ z gs (c30rPressure_forces_metric_nonsingular G _ z hp)

#print axioms c30rTrueHeightConormalKillsActualTangent
#print axioms c30rTrueStationaryGraphUnitNormal
end
end EMClassification.Tod4
