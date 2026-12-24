import integration_tod3.SpinActualNativeConformalDirac
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! C30R equality transport: the real logarithmic electric field
makes the original improved derivative exactly the conformal
parallel-spinor derivative on the same λ²h. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinImprovedCov (h : SpatialCov2) (u : SpaceModel→ℝ) (i : Ix3)
    (z : SpaceModel→Spin) (x : SpaceModel) : Spin :=
  let E := (actualSpinFrame (h x)).transpose.mulVec (fun j=>normCutSpatialPartial u x j)
  let V := fun j=>actualSpinCoframe (h x) j i
  actualNativeSpinCov h i z x+(1/2:ℂ) • clV E (clV V (z x))

def actualNativeSpinHalfConformal (u : SpaceModel→ℝ) (z : SpaceModel→Spin)
    (x : SpaceModel) : Spin :=
  (Real.exp (-u x/2):ℂ) • z x

theorem actual_native_spin_conformal_delta_connection_cancel (V E : Tangent) (q : Spin) :
    writtenSpinConnection (nativeSpinConformalRotationDelta V E) q-
        ((dot V E/2:ℝ):ℂ) • q=(1/2:ℂ) • clV E (clV V q) := by
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,nativeSpinConformalRotationDelta] <;>
    spin_components

theorem actual_native_spin_true_electric_pair (P F : SpinRealMatrix) (e : Tangent)
    (J : F*P=1) (i : Ix3) :
    dot (fun j=>P j i) (F.transpose.mulVec e)=e i := by
  have E : (∑ k,P k i*(F.transpose.mulVec e) k)
      =(P.transpose.mulVec (F.transpose.mulVec e)) i := rfl
  have D : dot (fun j=>P j i) (F.transpose.mulVec e)=
      ∑ k,P k i*(F.transpose.mulVec e) k := by
    simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change _=P 0 i*(F.transpose.mulVec e) 0+
      (P 1 i*(F.transpose.mulVec e) 1+P 2 i*(F.transpose.mulVec e) 2)
    ring
  rw [D,E,Matrix.mulVec_mulVec,←Matrix.transpose_mul,J,Matrix.transpose_one,Matrix.one_mulVec]

theorem actual_native_spin_frameGamma_conformal_slots
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y,0<ℓ y) (x : SpaceModel) (ld : DifferentiableAt ℝ ℓ x) (i : Ix3) :
    let V := fun j=>actualSpinCoframe (h x) j i
    let E := (actualSpinFrame (h x)).transpose.mulVec (nativeSpinConformalLogDifferential ℓ x)
    actualNativeSpinFrameGamma (nativeSpinConformalMetric h ℓ) x i=
      actualNativeSpinFrameGamma h x i+nativeSpinConformalRotationDelta V E := by
  dsimp only
  let P := actualSpinCoframe (h x)
  let A := actualNativeSpinFrameGamma h x i
  let E := (actualSpinFrame (h x)).transpose.mulVec (nativeSpinConformalLogDifferential ℓ x)
  change actualSpinSkewCoefficients (actualNativeSpinConnection (nativeSpinConformalMetric h ℓ) i x)=_
  rw [actual_native_spin_conformal_connection_matrix h ℓ H sy po lp x ld i]
  funext k
  fin_cases k
  · change A 0+P 1 i*E 0-E 1*P 0 i=A 0+(E 0*P 1 i-P 0 i*E 1)
    ring
  · change A 1+P 2 i*E 0-E 2*P 0 i=A 1+(E 0*P 2 i-P 0 i*E 2)
    ring
  · change A 2+P 2 i*E 1-E 2*P 1 i=A 2+(E 1*P 2 i-P 1 i*E 2)
    ring

theorem actual_native_exp_log_differential (u : SpaceModel→ℝ) (x : SpaceModel)
    (ud : DifferentiableAt ℝ u x) :
    nativeSpinConformalLogDifferential (fun y=>Real.exp (u y)) x=
      fun i=>normCutSpatialPartial u x i := by
  funext i
  have E := ud.hasFDerivAt.exp
  unfold nativeSpinConformalLogDifferential normCutSpatialPartial
  rw [E.fderiv,smul_apply,smul_eq_mul]
  field_simp [(Real.exp_pos _).ne']

theorem actual_native_half_conformal_spin_axis
    (u : SpaceModel→ℝ) (x : SpaceModel) (ud : DifferentiableAt ℝ u x) (i : Ix3)
    (z : SpaceModel→Spin) (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinPartial i (actualNativeSpinHalfConformal u z) x=
      (Real.exp (-u x/2):ℂ) • (actualNativeSpinPartial i z x-
        ((normCutSpatialPartial u x i/2:ℝ):ℂ) • z x) := by
  let C := fun y=>Real.exp (-u y/2)
  have U : HasFDerivAt (fun y=> -u y/2) ((-1/2:ℝ) • fderiv ℝ u x) x := by
    convert ud.hasFDerivAt.const_smul (-1/2:ℝ) using 1
    funext y
    change -u y/2=(-1/2:ℝ)*u y
    ring
  have D := U.exp
  change HasFDerivAt C _ x at D
  funext a
  have Q := (Complex.ofRealCLM.hasFDerivAt.comp x D).mul (zd a).hasFDerivAt
  change HasFDerivAt (fun y=>(C y:ℂ)*z y a) _ x at Q
  change fderiv ℝ (fun y=>(C y:ℂ)*z y a) x (endUnitAxis i)=_
  rw [Q.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,Pi.smul_apply,Pi.sub_apply]
  change (C x:ℂ)*actualNativeSpinPartial i z x a+
    z x a*((C x*((-1/2:ℝ)*normCutSpatialPartial u x i):ℝ):ℂ)=_
  dsimp only [C]
  push_cast
  ring

theorem actual_native_half_conformal_improved_connection
    (h : SpatialCov2) (u : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (ud : DifferentiableAt ℝ u x) (i : Ix3)
    (z : SpaceModel→Spin) (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinCov (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i
      (actualNativeSpinHalfConformal u z) x=
      (Real.exp (-u x/2):ℂ) • actualNativeSpinImprovedCov h u i z x := by
  let P := actualSpinCoframe (h x)
  let F := actualSpinFrame (h x)
  let e := fun j=>normCutSpatialPartial u x j
  let E := F.transpose.mulVec e
  let V : Tangent := fun j=>P j i
  let A := actualNativeSpinFrameGamma h x i
  let L := nativeSpinConformalRotationDelta V E
  let m := Real.exp (-u x/2)
  let q := z x
  have T := actual_native_spin_frameGamma_conformal_slots h (fun y=>Real.exp (u y)) H sy po
    (fun y=>Real.exp_pos _) x ud.exp i
  dsimp only at T
  rw [actual_native_exp_log_differential u x ud] at T
  change actualNativeSpinFrameGamma (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) x i=A+L at T
  have I := actual_native_spin_true_electric_pair P F e
    (actual_spin_coframe_dual_exact (h x) (sy x) (po x)).2 i
  have K := actual_native_spin_conformal_delta_connection_cancel V E q
  have Idot : dot V E=e i := I
  rw [Idot] at K
  unfold actualNativeSpinCov
  rw [actual_native_half_conformal_spin_axis u x ud i z zd,T]
  change (m:ℂ) • (actualNativeSpinPartial i z x-((e i/2:ℝ):ℂ) • q)+
      writtenSpinConnection (A+L) ((m:ℂ) • q)=_
  have Q : writtenSpinConnection (A+L) ((m:ℂ) • q)=
      (m:ℂ) • (writtenSpinConnection A q+writtenSpinConnection L q) := by
    funext a
    fin_cases a <;> apply Complex.ext <;> simp only [writtenSpinConnection] <;> spin_components
  rw [Q,←smul_add]
  congr 1
  unfold actualNativeSpinImprovedCov actualNativeSpinCov
  change (actualNativeSpinPartial i z x-((e i/2:ℝ):ℂ) • q)+
      (writtenSpinConnection A q+writtenSpinConnection L q)=
    (actualNativeSpinPartial i z x+writtenSpinConnection A q)+(1/2:ℂ) • clV E (clV V q)
  rw [←K]
  abel

#print axioms actual_native_spin_conformal_delta_connection_cancel
#print axioms actual_native_half_conformal_spin_axis
#print axioms actual_native_half_conformal_improved_connection
end
end EMClassification.Tod3.SpinClifford
