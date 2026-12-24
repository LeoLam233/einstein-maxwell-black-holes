import C30RSeatHorizontalBaseGeometry
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem c30rTrueGlobalLPositive (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (x:M) (hf:c30rOriginalF H x<1) :
    0<c30rGlobalL Q s x := by
  obtain ⟨l0,l1⟩:=c30rLambda_price s hs
  have qp:=(sharp_parameters_positive _ _ l0 l1 hf).1
  have ep:=c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q x hf
  obtain ⟨eps,_,de,_⟩:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 x ep
  exact div_pos ((sq_pos_of_pos eps).trans_le de) qp

/-- Start with a sharp unit normal in the original tangent fiber. Its
actual transformed horizontal lift is unit, is normal to every lift of
a tangent vector, and its pairing with the genuine vertical field Y
is the scaled lapse. No independently supplied transformed normal,
lapse, or equality of the two lapse readings occurs among the inputs. -/
theorem c30rTrueTransformedNormalFromSharp
    (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (x:M) (hf:c30rOriginalF H x<1)
    (w:TVec x→L[ℝ]ℝ) (hw:w (H.T x)=1-actualPhysicalD H Q.a Q.b Q.ψ s x)
    (ν:TVec x) (unit:c30rGlobalSharpTensor Q s x ν ν= -1) :
    let T:=H.T x
    let D:=actualPhysicalD H Q.a Q.b Q.ψ s x
    let L:=c30rGlobalL Q s x
    let a:=Real.sqrt (1-s^2)
    let P:=actualRankLift x T w D
    let E:=originalHorizontalLift H.g x T w a D (c30rSourceLambda s) (sharpQ (c30rSourceLambda s) (c30rOriginalF H x))
    let n:=E (L^(-(1/3):ℝ) • ν)
    D*H.g x (P n) (P n)= -1 ∧
    (∀ U:TVec x,c30rGlobalSharpTensor Q s x ν U=0 → D*H.g x (P n) (P (E U))=0) ∧
    -(D*H.g x (P (a • T)) (P n))=a*L^(-(2/3):ℝ)*(-c30rGlobalSharpTensor Q s x ν T) := by
  intro T D L a P E n
  let ρ:=L^(-(1/3):ℝ)
  let k:=L^(-(2/3):ℝ)
  let B:=c30rGlobalBaseTensor Q s x
  let X:=c30rHorizontalShiftForm H s x
  have lp:0<L:=c30rTrueGlobalLPositive Q s ⟨hs.1,hs.2.le⟩ x hf
  have ap:0<a:=Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have kp:0<k:=Real.rpow_pos_of_pos lp _
  have square:ρ*ρ=k:=by
    change L^(-(1/3):ℝ)*L^(-(1/3):ℝ)=L^(-(2/3):ℝ)
    rw [←Real.rpow_add lp]
    norm_num
  have factor:ρ=L*k*k:=by
    change L^(-(1/3):ℝ)=L*L^(-(2/3):ℝ)*L^(-(2/3):ℝ)
    conv_rhs => lhs; lhs; rw [←Real.rpow_one L]
    rw [←Real.rpow_add lp,←Real.rpow_add lp]
    norm_num
  have cf (U V:TVec x):c30rGlobalSharpTensor Q s x U V=k*B U V:=by
    rw [c30rGlobalSharpIsSameBaseConformal];rfl
  have sym : B T ν=B ν T:=by
    change D*(H.g x T ν-_*(H.g x T T*H.g x T ν))=D*(H.g x ν T-_*(H.g x T ν*H.g x T T))
    rw [actualMetric_symmetry H.g H.lorentz x T ν]
    ring
  have met (U V:TVec x):D*H.g x (P (E U)) (P (E V))=B U V:=(c30rTrueLiftGeometry Q s hs x hf w hw U V).1
  have shift:D*H.g x (P (a • T)) (P n)=X (ρ • ν):=(c30rTrueLiftGeometry Q s hs x hf w hw (ρ • ν) ν).2.1
  have bshift:B T ν=L/a*X ν:=c30rActualBaseStationaryShift Q s hs x hf ν
  rw [cf] at unit
  refine ⟨?_,?_,?_⟩
  · change D*H.g x (P (E (ρ • ν))) (P (E (ρ • ν)))= -1
    rw [met]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [←mul_assoc,square];exact unit
  · intro U hz
    change D*H.g x (P (E (ρ • ν))) (P (E U))=0
    rw [met]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [cf] at hz
    rw [(mul_eq_zero.mp hz).resolve_left kp.ne',mul_zero]
  · rw [shift,cf,map_smul,smul_eq_mul,←sym,bshift]
    have nz:L≠0:=lp.ne'
    have az:a≠0:=ap.ne'
    rw [factor]
    field_simp [az]
    ring

#print axioms c30rTrueTransformedNormalFromSharp
end
end EMClassification.Tod4
