import TOD2_NORM_NATIVE_COLLAR_AXIS_AND_PLANE_EXACT
import TOD2_NORM_COLLAR_NATIVE_VERTICAL_WORDS_R2

/-! Exact germs for D and Ω on the actual nearby spacetime
collar, using open original far data. This turns the real
D_w in the mixed pricing into the very same original
native 33 reading before taking estimates. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4730
set_option maxHeartbeats 4350000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "X" => NormPlane
local notation "w" => normTransverseVerticalDirection
local notation "u" => normTransverseHorizDirection

theorem norm_actual_true_collar_D_Omega_same_raw_germs
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z:ℝ) (v:X→ℝ) (vr:ContDiff ℝ 2 v) (x:U)
    (raw:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v y) ∧
      ∀i,DifferentiableAt ℝ (fun z=>b z i) (normPhysicalUnscaledTransverseCollar Z v y)) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := sectionPullOne J (normNativeSourceTwist g 1)
    let O := normActualNativeTwistCutWords f b h
    (fun y=>W y w)=ᶠ[𝓝 x] (fun y=>O (P y) (2:Ix3).succ) ∧
    ∀i:Fin 2,(fun y=>W y (u i))=ᶠ[𝓝 x]
      (fun y=>O (P y) i.castSucc.succ+fderiv ℝ v y.2 (normTruePlanarEndpointAxis i)*O (P y) (2:Ix3).succ) := by
  intro P J g W O
  refine ⟨raw.mono fun y hy=>?_,fun i=>raw.mono fun y hy=>?_⟩
  · exact (norm_actual_true_twist_reads_both_tilted_collar_axes f b h Z v y vr.contDiffAt hy.1 hy.2).1
  · have eq : u i=(0,normTruePlanarEndpointAxis i) := by fin_cases i <;> rfl
    rw [eq]
    exact (norm_actual_true_twist_reads_both_tilted_collar_axes f b h Z v y vr.contDiffAt hy.1 hy.2).2 i

theorem norm_actual_tilted_twist_Omega_from_raw_germ
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z:ℝ) (v:X→ℝ) (vr:ContDiff ℝ 2 v) (x:U)
    (τ:ℝ) (τ0:0≤τ) (τ1:τ≤1/48)
    (raw:∀ᶠ a in 𝓝 x,
      let y := normPhysicalUnscaledTransverseCollar Z v a
      DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      0<f y ∧ (∀i j,h y i j=h y j i) ∧ 1/2≤b y 2 ∧
      (∀i j:Ix3,|h y i j-(if i=j then 1 else 0)|≤τ) ∧
      ∀i:Fin 2,|normActualTransverseShiftRatio b y i|≤τ) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := sectionPullOne J (normNativeSourceTwist g 1)
    let L := f∘P
    let D := fun y=>W y w
    let A := normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v
    let C := fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P y))
    let ell := fun y=>normActualNativeEllOfRawWords f b h (P y)
    ∀i:Fin 2,(fun y=>W y (u i))=ᶠ[𝓝 x]
      (fun y=>A y i*D y+∑j,C y i j*(fderiv ℝ L y (u j)-A y j*fderiv ℝ L y w)+L y*ell y i) := by
  intro P J g W L D A C ell i
  filter_upwards [raw] with y hy
  obtain ⟨fr,br,f0,hS,bt,hh,hq⟩ := hy
  have s := norm_actual_true_collar_Omega_equals_physical_twist_at_ordinary_point
    f b h Z τ v y vr.contDiffAt fr br f0 τ0 τ1 hS bt hh hq
  have e := congrFun s i
  change W y (u i)=D y*A y i+(∑j,C y i j*(fderiv ℝ L y (u j)-fderiv ℝ L y w*A y j))+
    L y*ell y i at e
  exact e.trans (by simp only [mul_comm (D y) (A y i),mul_comm (fderiv ℝ L y w)])

end
end EMClassification
#print axioms EMClassification.norm_actual_true_collar_D_Omega_same_raw_germs
#print axioms EMClassification.norm_actual_tilted_twist_Omega_from_raw_germ
