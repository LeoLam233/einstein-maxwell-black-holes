import C30RSeatHorizontalFuturePaths
import TOD4_HORIZONTAL_ACTUAL_LIFT_R5
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def c30rGlobalBaseTensor (Q:ActualNormalizedErnstPotentials H) (s:ℝ) : MetricField M := fun x=>
  let ξ:=H.g x (H.T x)
  actualPhysicalD H Q.a Q.b Q.ψ s x • (H.g x-c30rRankWeight H s x • ξ.smulRight ξ)

def c30rHorizontalShiftForm (H:ClassificationInput (M:=M) (S:=S)) (s:ℝ) (x:M) : TVec x→L[ℝ]ℝ :=
  (Real.sqrt (1-s^2)/sharpQ (c30rSourceLambda s) (c30rOriginalF H x)) • H.g x (H.T x)

theorem c30rGlobalSharpIsSameBaseConformal (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (x:M) :
    c30rGlobalSharpTensor Q s x=c30rGlobalL Q s x^(-(2/3):ℝ) • c30rGlobalBaseTensor Q s x := by
  unfold c30rGlobalSharpTensor c30rSharpFactor c30rGlobalBaseTensor
  rw [smul_smul]

theorem c30rTrueLiftGeometry (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (x:M)
    (hf:c30rOriginalF H x<1) (w:TVec x→L[ℝ]ℝ) (hw:w (H.T x)=1-actualPhysicalD H Q.a Q.b Q.ψ s x) (U V:TVec x) :
    let T:=H.T x
    let D:=actualPhysicalD H Q.a Q.b Q.ψ s x
    let l:=c30rSourceLambda s
    let q:=sharpQ l (c30rOriginalF H x)
    let a:=Real.sqrt (1-s^2)
    let P:=actualRankLift x T w D
    let E:=originalHorizontalLift H.g x T w a D l q
    D*H.g x (P (E U)) (P (E V))=c30rGlobalBaseTensor Q s x U V ∧
    D*H.g x (P (a • T)) (P (E U))=c30rHorizontalShiftForm H s x U ∧
    c30rGlobalSharpTensor Q s x U V=c30rGlobalL Q s x^(-(2/3):ℝ)*D*H.g x (P (E U)) (P (E V)) := by
  intro T D l q a P E
  obtain ⟨l0,l1⟩:=c30rLambda_price s ⟨hs.1,hs.2.le⟩
  have qp:0<q:=(sharp_parameters_positive _ _ l0 l1 hf).1
  have ep:=c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x hf
  have dd:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2.le x ep
  have dp:0<D:=(sq_pos_of_pos dd.1).trans_le dd.2.2.1
  have ap:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have tt:H.g x T T= -c30rOriginalF H x := by simp [T,c30rOriginalF]
  obtain ⟨metric,shift⟩:=trueHorizontalMetric_choiceFree H.g H.lorentz x T U V w a D l q (c30rOriginalF H x)
    ap.ne' dp.ne' qp.ne' tt rfl hw
  have met:D*H.g x (P (E U)) (P (E V))=c30rGlobalBaseTensor Q s x U V := by
    rw [metric]
    change D*(H.g x U V- _*H.g x T U*H.g x T V)=D*(H.g x U V- _*(H.g x T U*H.g x T V))
    simp only [c30rRankWeight,sharpC,sharpQ,c30rOriginalF,l,q]
    ring
  refine ⟨met,shift,?_⟩
  rw [c30rGlobalSharpIsSameBaseConformal]
  change _*c30rGlobalBaseTensor Q s x U V=_
  rw [←met,mul_assoc]

theorem c30rActualBaseStationaryShift (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (x:M)
    (hf:c30rOriginalF H x<1) (U:TVec x) :
    c30rGlobalBaseTensor Q s x (H.T x) U=
      (c30rGlobalL Q s x/Real.sqrt (1-s^2))*c30rHorizontalShiftForm H s x U := by
  let T:=H.T x
  let f:=c30rOriginalF H x
  let D:=actualPhysicalD H Q.a Q.b Q.ψ s x
  let l:=c30rSourceLambda s
  let q:=sharpQ l f
  let a:=Real.sqrt (1-s^2)
  have h:=c30rLambda_price s ⟨hs.1,hs.2.le⟩
  have q0:q≠0:=(sharp_parameters_positive _ _ h.1 h.2 hf).1.ne'
  have ap:a≠0:=(Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])] : 0<1-s^2)).ne'
  have tt:H.g x T T=-f:=by simp [f,T,c30rOriginalF]
  change D*(H.g x T U-(sharpC l f/q^2)*(H.g x T T*H.g x T U))=(D/q/a)*((a/q)*H.g x T U)
  rw [tt]
  have e:q^2+f*sharpC l f=1:=by unfold q sharpQ sharpC;ring
  field_simp [q0,ap]
  nlinarith only [congrArg (fun k:ℝ=>D*H.g x T U*k) e]

#print axioms c30rTrueLiftGeometry
#print axioms c30rActualBaseStationaryShift
end
end EMClassification.Tod4
