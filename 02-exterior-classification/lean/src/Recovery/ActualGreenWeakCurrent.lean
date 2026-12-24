import integration_tod3.SpinActualNativeGreenIntegral
import integration_tod3.RecoveryActualGreenOuterSphere
import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5

/-! C30R's Euclidean Green current in the true developed coordinates.
Two genuine scalar functions determine the current; the mixed
first-derivative terms cancel pointwise. Testing over the real
Lebesgue measure uses the actual compact directional FTC. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Function SpinClifford Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualMPWrittenLaplacian (f : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,normCutSpatialPartial (fun y=>normCutSpatialPartial f y i) x i

def actualMPWrittenGreenCurrent (G V : SpaceModel→ℝ) (i : Ix3) (x : SpaceModel) : ℝ :=
  G x*normCutSpatialPartial V x i-V x*normCutSpatialPartial G x i

theorem actual_MP_written_Green_current_local_C1
    (G V : SpaceModel→ℝ) (x : SpaceModel) (g : ContDiffAt ℝ 2 G x) (v : ContDiffAt ℝ 2 V x) (i : Ix3) :
    ContDiffAt ℝ 1 (actualMPWrittenGreenCurrent G V i) x := by
  have b (U : SpaceModel→ℝ) (h : ContDiffAt ℝ 2 U x) :
      ContDiffAt ℝ 1 (fun y=>normCutSpatialPartial U y i) x :=
    (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact ((g.of_le (by norm_num)).mul (b V v)).sub ((v.of_le (by norm_num)).mul (b G g))

theorem actual_MP_written_Green_current_divergence
    (G V : SpaceModel→ℝ) (x : SpaceModel) (g : ContDiffAt ℝ 2 G x) (v : ContDiffAt ℝ 2 V x) :
    (∑ i : Ix3,normCutSpatialPartial (actualMPWrittenGreenCurrent G V i) x i)=
      G x*actualMPWrittenLaplacian V x-V x*actualMPWrittenLaplacian G x := by
  have b (U : SpaceModel→ℝ) (h : ContDiffAt ℝ 2 U x) (i : Ix3) :
      DifferentiableAt ℝ (fun y=>normCutSpatialPartial U y i) x :=
    (((h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const :
      ContDiffAt ℝ 1 (fun y=>normCutSpatialPartial U y i) x)).differentiableAt one_ne_zero
  have dg := g.differentiableAt (by norm_num)
  have dv := v.differentiableAt (by norm_num)
  have S (i : Ix3) :
      normCutSpatialPartial (actualMPWrittenGreenCurrent G V i) x i=
        G x*normCutSpatialPartial (fun y=>normCutSpatialPartial V y i) x i-
        V x*normCutSpatialPartial (fun y=>normCutSpatialPartial G y i) x i := by
    unfold actualMPWrittenGreenCurrent
    have H := (((dg.hasFDerivAt.mul (b V v i).hasFDerivAt).sub
      (dv.hasFDerivAt.mul (b G g i).hasFDerivAt))).fderiv
    change fderiv ℝ (fun y=>G y*normCutSpatialPartial V y i-V y*normCutSpatialPartial G y i) x=_ at H
    unfold normCutSpatialPartial at H ⊢
    rw [H]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  simp only [S,actualMPWrittenLaplacian,Finset.sum_sub_distrib,Finset.mul_sum]

theorem actual_MP_Green_cutoff_weak_flux
    (Ω : Set SpaceModel) (O : IsOpen Ω) (G V χ : SpaceModel→ℝ)
    (Hs : ContDiff ℝ 1 χ) (Hk : HasCompactSupport χ) (Ho : tsupport χ⊆Ω)
    (H₁ : ContDiffOn ℝ 2 G Ω) (H₂ : ContDiffOn ℝ 2 V Ω)
    (harmG : ∀ x∈Ω,actualMPWrittenLaplacian G x=0)
    (harmV : ∀ x∈Ω,actualMPWrittenLaplacian V x=0) :
    (∫ x,∑ i : Ix3,normCutSpatialPartial χ x i*actualMPWrittenGreenCurrent G V i x)=0 := by
  let W := actualMPWrittenGreenCurrent G V
  let C := fun i (x : SpaceModel)=>χ x*W i x
  have sub (i : Ix3) : tsupport (C i)⊆tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (show χ x*W i x=0 by rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
  have Sk (i : Ix3) : HasCompactSupport (C i) := Hk.of_isClosed_subset (isClosed_tsupport _) (sub i)
  have localC (x : SpaceModel) (hx : x∈Ω) (i : Ix3) : ContDiffAt ℝ 1 (W i) x :=
    actual_MP_written_Green_current_local_C1 G V x
      ((H₁ x hx).contDiffAt (O.mem_nhds hx)) ((H₂ x hx).contDiffAt (O.mem_nhds hx)) i
  have Sc (i : Ix3) : ContDiff ℝ 1 (C i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈Ω
    · exact Hs.contDiffAt.mul (localC x hx i)
    · have no : x∉tsupport χ := fun h=>hx (Ho h)
      have Z : ∀ᶠ y in 𝓝 x,y∉tsupport χ := (isClosed_tsupport χ).isOpen_compl.mem_nhds no
      refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      apply Z.mono
      intro y hy
      change χ y*W i y=0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  have all (x : SpaceModel) :
      (∑ i : Ix3,normCutSpatialPartial (C i) x i)=∑ i : Ix3,normCutSpatialPartial χ x i*W i x := by
    by_cases hx : x∈Ω
    · have E (i : Ix3) : normCutSpatialPartial (C i) x i=
          χ x*normCutSpatialPartial (W i) x i+normCutSpatialPartial χ x i*W i x := by
        have K := (((Hs.differentiable one_ne_zero x).hasFDerivAt.mul
          ((localC x hx i).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
        change fderiv ℝ (fun y=>χ y*W i y) x=_ at K
        unfold normCutSpatialPartial
        change fderiv ℝ (fun y=>χ y*W i y) x _=_
        rw [K]
        simp only [add_apply,smul_apply,smul_eq_mul]
        ring
      have D := actual_MP_written_Green_current_divergence G V x
        ((H₁ x hx).contDiffAt (O.mem_nhds hx)) ((H₂ x hx).contDiffAt (O.mem_nhds hx))
      rw [harmG x hx,harmV x hx,mul_zero,mul_zero,sub_zero] at D
      change (∑ i : Ix3,normCutSpatialPartial (W i) x i)=0 at D
      simp only [E,Finset.sum_add_distrib,←Finset.mul_sum,D,mul_zero,zero_add]
    · have no : x∉tsupport χ := fun h=>hx (Ho h)
      have D : normCutSpatialPartial χ x = fun _=>0 := by
        funext i
        unfold normCutSpatialPartial
        rw [fderiv_of_notMem_tsupport ℝ no]
        rfl
      have E (i : Ix3) : normCutSpatialPartial (C i) x i=0 := by
        have K : x∉tsupport (C i) := fun h=>no (sub i h)
        unfold normCutSpatialPartial
        rw [fderiv_of_notMem_tsupport ℝ K]
        rfl
      simp only [E,D,zero_mul,Finset.sum_const_zero]
  have I (i : Ix3) : Integrable (fun y=>normCutSpatialPartial (C i) y i) :=
    (((Sc i).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((Sk i).fderiv_apply ℝ (endUnitAxis i))
  change (∫ x,∑ i : Ix3,normCutSpatialPartial χ x i*W i x)=0
  rw [←show (fun x=>∑ i : Ix3,normCutSpatialPartial (C i) x i)=
    (fun x=>∑ i : Ix3,normCutSpatialPartial χ x i*W i x) from funext all]
  rw [integral_finsetSum _ (fun i _=>I i)]
  apply Finset.sum_eq_zero
  intro i _
  exact actual_native_compact_directional_integral_zero (C i) (Sc i) (Sk i) (endUnitAxis i)

#print axioms actual_MP_written_Green_current_local_C1
#print axioms actual_MP_written_Green_current_divergence
#print axioms actual_MP_Green_cutoff_weak_flux
end
end EMClassification.Tod3.Recovery
