import TOD2_NORM_TRUE_COLLAR_D_O_PHYSICAL_GERMS
import TOD2_NORM_ACTUAL_FINAL_RADIAL_TRANSPOSE_PRICES_R3
import TOD2_NORM_SAME_PHYSICAL_PLANE_CIRCLE_BUDGET_R2
import TOD2_NORM_ACTUAL_PLANE_SHIFT_READS_ITS_RADIAL_GAUGE_R2

/-! Insert the genuine same-plane one-form into the
original final radial Stokes integrand. The horizontal
derivatives are those of f restricted to this plane, and
the D and G slots are its actual unscaled transverse
readings. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4860
set_option maxHeartbeats 4650000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "w" => normTransverseVerticalDirection
local notation "u" => normTransverseHorizDirection

theorem norm_actual_Stokes_twist_row_is_same_native_physical_plane
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (Z:ℝ) (z0:0<Z)
    (v:X→ℝ) (x:X) (vr:ContDiffAt ℝ 2 v x) (τ:ℝ) (τ0:0≤τ) (τ1:τ≤1/48)
    (phase:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      0<f y ∧ (∀i j,h y i j=h y j i) ∧ 1/2≤b y 2 ∧
      (∀i j:Ix3,|h y i j-(if i=j then 1 else 0)|≤τ) ∧
      ∀i:Fin 2,|normActualTransverseShiftRatio b y i|≤τ) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let P₀ := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := normNativeSourceTwist g 1
    let Ω := normSameSectionTwist (sectionPullOne P₀ W) x
    let D := sectionPullOne J W (0,x) w
    let G := fderiv ℝ (f∘P) (0,x) w
    let l := fun y=>f (P (0,y))
    let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v x
    let C := normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P (0,x)))
    let ell := normActualNativeEllOfRawWords f b h (P (0,x))
    Ω=D • A+normTransverseAct C (normGrad l x-G • A)+l x • (ell 0,ell 1) := by
  intro P J P₀ g W Ω D G l A C ell
  obtain ⟨fr,br,f0,hs,bt,hh,hq⟩ := phase
  let a:U := (0,x)
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have fR := fr.comp a ((norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide))
  have chain : fderiv ℝ l x=(fderiv ℝ (f∘P) a).comp I := (fR.hasFDerivAt.comp x I.hasFDerivAt).fderiv
  have grd (i:Fin 2) :
      fderiv ℝ l x (normTruePlanarEndpointAxis i)=fderiv ℝ (f∘P) a (u i) := by
    have eq : I (normTruePlanarEndpointAxis i)=u i := by fin_cases i <;> rfl
    rw [chain,ContinuousLinearMap.comp_apply,eq]
  have p (i:Fin 2) : sectionPullOne P₀ W x (normTruePlanarEndpointAxis i)=sectionPullOne J W a (u i) := by
    have eq : u i=(0,normTruePlanarEndpointAxis i) := by fin_cases i <;> rfl
    rw [eq]
    exact norm_actual_native_collar_horizontal_reads_same_plane Z z0 v x vr W _
  have row := norm_actual_true_collar_Omega_equals_physical_twist_at_ordinary_point
    f b h Z τ v a vr fr br f0 τ0 τ1 hs bt hh hq
  let b₀ := normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v a
  have rowᵢ (i:Fin 2) : sectionPullOne J W a (u i)=
      D*b₀ i+∑j,C i j*(fderiv ℝ l x (normTruePlanarEndpointAxis j)-G*b₀ j)+l x*ell i := by
    have q := congrFun row i
    change sectionPullOne J W a (u i)=
      D*b₀ i+∑j,C i j*(fderiv ℝ (f∘P) a (u j)-G*b₀ j)+l x*ell i at q
    simpa only [grd] using q
  apply Prod.ext
  · change sectionPullOne P₀ W x (normTruePlanarEndpointAxis 0)=_
    rw [p,rowᵢ]
    simp only [Fin.sum_univ_two,normTransverseAct,normPlaneAct,normGrad,Prod.fst_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rfl
  · change sectionPullOne P₀ W x (normTruePlanarEndpointAxis 1)=_
    rw [p,rowᵢ]
    simp only [Fin.sum_univ_two,normTransverseAct,normPlaneAct,normGrad,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_Stokes_twist_row_is_same_native_physical_plane
