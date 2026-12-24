import C30RSeatHorizontalGenuineGram
import C30RSeatHorizontalPhysicalFrame
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- Contravariant shift on the original spacelike graph, to be
identified with the true g'(Y,E·) measured in the registered gauge. -/
def c30rGenuineHorizontalShift (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel) (i:Ix3):ℝ:=
  let z:=c30rHeightPoint w b
  let L:=c30rGlobalL Q s (c30rLocalGraphInSpacetime D p w b)
  Real.sqrt (1-s^2)/L*c30rGraphSpatialShift (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z i

theorem c30rActualHorizontalShiftIsMetricDual
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) (i:Ix3) :
    let y:=c30rLocalGraphInSpacetime D p w b
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
    (∑ j,c30rGenuineHorizontalShift D Q p s w b j*h j i)=c30rHorizontalShiftForm H s y (S (endUnitAxis i)) := by
  intro y h S
  let z:=c30rHeightPoint w b
  let f:=c30rHeightSlope w
  let G:=c30rGSharpFromOriginal D Q p s
  let n:=stationaryGraphNormalCoord G f z
  let Ns:=(Real.sqrt (stationaryGraphPressure G f z))⁻¹
  let J:SpaceTimeModel→L[ℝ]TVec y:=mfderiv STModel STModel (c30rSourceRoom D p) z
  let ν:=J n
  let Xb:=c30rGraphSpatialShift G f z
  let U:=fun j:Ix3=>S (endUnitAxis j)
  let T:=H.T y
  let B:=c30rGlobalBaseTensor Q s y
  let X:=c30rHorizontalShiftForm H s y
  let L:=c30rGlobalL Q s y
  let a:=Real.sqrt (1-s^2)
  have col(j:Ix3):J (c30rGraphTangentColumn (f z) j)=U j:=(c30rTrueNativeGraphColumn D p w b wd hz j).symm
  have clock:J (eAxis 0)=T:=c30rSourceClockIsOriginal D p z hz
  have spl:T=Ns • ν+∑ j,Xb j • U j:=by
    have c:=congrArg J (c30rGraphTimeReallySplitsIntoNormalAndShift G f z (c30rPhysicalSharp_symmetric D Q p s z) hp)
    simpa only [clock,map_add,map_smul,map_sum,col] using c
  have lp:0<L:=c30rTrueGlobalLPositive Q s ⟨hs.1,hs.2.le⟩ y hf
  have ap:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have zero:c30rGlobalSharpTensor Q s y ν (U i)=0:=(c30rTrueStationaryGraphUnitNormal D Q p s w b wd hz hp).2.1 (endUnitAxis i)
  have ort:B ν (U i)=0:=by
    rw [c30rGlobalSharpIsSameBaseConformal] at zero
    change L^(-(2/3):ℝ)*B ν (U i)=0 at zero
    exact (mul_eq_zero.mp zero).resolve_left (Real.rpow_pos_of_pos lp _).ne'
  have dual:B T (U i)=L/a*X (U i):=c30rActualBaseStationaryShift Q s hs y hf _
  have price:(∑ j,Xb j*h j i)=L/a*X (U i):=by
    change (∑ j,Xb j*B (U j) (U i))=L/a*X (U i)
    rw [spl] at dual
    simpa only [map_add,map_smul,map_sum,_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,ort,mul_zero,zero_add] using dual
  change (∑ j,(a/L*Xb j)*h j i)=X (U i)
  calc
    _=a/L*∑ j,Xb j*h j i:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
    _=_:=by rw [price];field_simp [lp.ne',ap.ne']

/-- An identity between the volume of the actual horizontal graph and
its own physical shift, and the original sharp stationary PDE flux. -/
theorem c30rPhysicalHorizontalCurrentEqualsSharpFlux
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) (i:Ix3) :
    let z:=c30rHeightPoint w b
    let G:=c30rGSharpFromOriginal D Q p s
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    Real.sqrt h.det*c30rGenuineHorizontalShift D Q p s w b i=
      -Real.sqrt (1-s^2)*stationaryGraphSpatialFlux G (c30rHeightSlope w) z i := by
  intro z G h
  let y:=c30rLocalGraphInSpacetime D p w b
  let L:=c30rGlobalL Q s y
  let a:=Real.sqrt (1-s^2)
  let P:=stationaryGraphPressure G (c30rHeightSlope w) z
  let n:=stationaryGraphNormalCoord G (c30rHeightSlope w) z
  let V:=chartVolumeDensity G z
  have vv:L⁻¹*Real.sqrt h.det=Real.sqrt P*V:=(c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s ⟨hs.1,hs.2.le⟩ w b wd hz hf hp).2
  have nz:(Real.sqrt P)≠0:=(Real.sqrt_pos.mpr hp).ne'
  change Real.sqrt h.det*(a/L*(-(Real.sqrt P)⁻¹*n i.succ))= -a*(V*n i.succ)
  rw [div_eq_mul_inv]
  calc
    _= -a*(L⁻¹*Real.sqrt h.det)*(Real.sqrt P)⁻¹*n i.succ:=by ring
    _=_:=by rw [vv];field_simp [nz]

#print axioms c30rActualHorizontalShiftIsMetricDual
#print axioms c30rPhysicalHorizontalCurrentEqualsSharpFlux
end
end EMClassification.Tod4

