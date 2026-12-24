import TOD2_NORM_ACTUAL_PLANE_G_AND_LAPSE_SHARE_POSITIVE_PRICE
import TOD2_NORM_COLLAR_NATIVE_VERTICAL_WORDS_R2
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2

/-! The positive lapse carrier controls the actual same
planar G, defined by the true unscaled collar, as well as
the intrinsic gradient and f/R. The crude stronger decay
and repeated vertical word supplied to the multiplier are
read from the very same positive original f. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4770
set_option maxHeartbeats 4340000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "w" => normTransverseVerticalDirection
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_graph_positive_native_lapse_G_and_second
    (f:E→ℝ) (Z δ K L:ℝ) (z0:0<Z) (d0:0<δ) (k0:0≤K) (l0:0≤L)
    (v:X→ℝ) (vr:ContDiff ℝ 2 v) (x:X)
    (amp:∀x,|v x|≤normTransverseRadius Z x/4)
    (slope:∀j:Fin 2,|fderiv ℝ v x (normTruePlanarEndpointAxis j)|≤L)
    (near:∀ᶠ y in 𝓝 ((0,x):U),DifferentiableAt ℝ f (normPhysicalUnscaledTransverseCollar Z v y))
    (phase:let p := normPhysicalUnscaledTransverseCollar Z v (0,x)
      let r := ‖p‖
      ContDiffAt ℝ 2 f p ∧ 0<f p ∧ f p≤K*r^(-δ:ℝ) ∧
      (∀j:Ix3,|D f (endUnitAxis j) p|≤K*r^(-1-δ/2:ℝ)*Real.sqrt (f p)) ∧
      |D f (endUnitAxis 2) p|≤K*r^(-1-δ:ℝ) ∧
      |D (D f (endUnitAxis 2)) (endUnitAxis 2) p|≤K*r^(-2-δ:ℝ)) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let R := normTransverseRadius Z x
    let g := fun y:U=>fderiv ℝ (f∘P) y w
    let G := g (0,x)
    let grad := normGrad (fun p=>f (P (0,p))) x
    let p := R^(-1-δ/2:ℝ)*Real.sqrt (f (P (0,x)))
    f (P (0,x))/R≤Real.sqrt (K*2^δ)*p ∧
      |G|≤K*2^(1+δ/2:ℝ)*p ∧ ‖grad‖≤(1+L)*(K*2^(1+δ/2:ℝ))*p ∧
      |G|≤(K*2^(1+δ:ℝ))*R^(-1-δ:ℝ) ∧
      R^2*|fderiv ℝ g (0,x) w|≤(K*2^(2+δ:ℝ))*R^(-δ:ℝ) := by
  intro P R g G grad p
  let y := P (0,x)
  obtain ⟨f2,fp,fV,fgrad,Gw,Gww⟩ := phase
  have fr := f2.differentiableAt (by decide)
  have trueG : G=D f (endUnitAxis 2) y := norm_actual_physical_vert_reads_native_at f Z v (0,x) vr.contDiffAt fr
  obtain ⟨q,s,t⟩ := norm_actual_planar_G_grad_and_f_share_original_P f Z v x δ K K L z0 d0 k0 k0 l0
    (vr.differentiable (by decide) x) amp slope ⟨fr,fp,fV,fgrad⟩
  have univar : fderiv ℝ (fun s:ℝ=>f (P (s,x))) 0 1=G := by
    let I : ℝ→L[ℝ]U := ContinuousLinearMap.inl ℝ ℝ X
    have h := (I.hasFDerivAt (x:=(0:ℝ))).add_const (0,x)
    have e : (fun s:ℝ=>I s+(0,x))=(fun s=>(s,x)) := by
      funext s
      apply Prod.ext <;> simp [I]
    rw [e] at h
    have cj := (norm_actual_physical_collar_map_is_C2 Z v (0,x) vr.contDiffAt).differentiableAt (by decide)
    have H : fderiv ℝ (fun s:ℝ=>f (P (s,x))) 0=(fderiv ℝ (f∘P) (0,x)).comp I :=
      by
        have ff : HasFDerivAt (f∘P) (fderiv ℝ (f∘P) (0,x)) (0,x) :=
          (fr.comp (0,x) cj).hasFDerivAt
        exact (ff.comp 0 h).fderiv
    rw [H]
    rfl
  rw [univar] at s
  obtain ⟨r₀,_,_,rate,_⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
  have Gᵣ : |G|≤(K*2^(1+δ:ℝ))*R^(-1-δ:ℝ) := by
    rw [trueG]
    exact Gw.trans ((mul_le_mul_of_nonneg_left (rate 1 (by norm_num)) k0).trans_eq (by ring))
  have qG := (norm_actual_physical_vertical_word_twice f Z v (0,x) vr f2 near).2
  have tG : |fderiv ℝ g (0,x) w|≤(K*2^(2+δ:ℝ))*R^(-2-δ:ℝ) := by
    rw [qG]
    exact Gww.trans ((mul_le_mul_of_nonneg_left (rate 2 (by norm_num)) k0).trans_eq (by ring))
  refine ⟨q,s,t,Gᵣ,(mul_le_mul_of_nonneg_left tG (sq_nonneg R)).trans_eq ?_⟩
  calc
    R^2*((K*2^(2+δ:ℝ))*R^(-2-δ:ℝ))=(K*2^(2+δ:ℝ))*(R^2*R^(-2-δ:ℝ)) := by ring
    _=_ := by rw [(norm_actual_true_plane_weight_times_powers R δ r₀).2.1]

end
end EMClassification
#print axioms EMClassification.norm_actual_graph_positive_native_lapse_G_and_second
