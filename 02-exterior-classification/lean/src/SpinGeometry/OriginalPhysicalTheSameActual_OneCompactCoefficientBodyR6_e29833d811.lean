
import C30RSeatSpin.OriginalPhysicalTheSameNearHorizonStationaryNormAndErnstValuesPayAllUniformPositiveTransformationDenominatorsR3
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The stationary deformation coefficients are one finite-dimensional
smooth function of the original (s,f,U), not a second choice of field.
On the true bounded near-horizon input body its first two derivatives
have a single bound, including at s=0. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

abbrev OriginalNearHorizonCoeffSource := ℝ × (ℝ × ℂ)
abbrev OriginalNearHorizonCoeffValue := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
local notation "Z" => OriginalNearHorizonCoeffSource
local notation "P" => OriginalNearHorizonCoeffValue

def nativeOriginalNearHorizonQ (z : Z) : ℝ := 1-((1-z.1)/(1+z.1))*z.2.1
def nativeOriginalNearHorizonChi (z : Z) : ℂ := z.2.2+(z.1:ℂ)*(1-z.2.2)
def nativeOriginalNearHorizonD (z : Z) : ℝ := Complex.normSq (nativeOriginalNearHorizonChi z)
def nativeOriginalNearHorizonL (z : Z) : ℝ := nativeOriginalNearHorizonD z/nativeOriginalNearHorizonQ z
def nativeOriginalNearHorizonMass (z : Z) : ℝ := (1+z.1)^2/(2*nativeOriginalNearHorizonL z)

def nativeOriginalHorizonNormalization (z : Z) : P :=
  let q:=nativeOriginalNearHorizonQ z
  let D:=nativeOriginalNearHorizonD z
  let L:=nativeOriginalNearHorizonL z
  let m:=nativeOriginalNearHorizonMass z
  (q,D,L,m,q⁻¹,D⁻¹,L⁻¹,m⁻¹,D*L^((-2:ℝ)/3))

def nativeOriginalNearHorizonSafe : Set Z :=
  {z | 0<1+z.1}∩{z | 0<nativeOriginalNearHorizonQ z}∩{z | 0<nativeOriginalNearHorizonD z}

def nativeOriginalNearHorizonCompactBody (B K : ℝ) : Set Z :=
  Icc 0 1 ×ˢ (Icc (-B) (1/2) ×ˢ {u : ℂ | ‖u‖≤K ∧ 1/4≤u.re})

theorem the_actual_s_parametric_projective_normalization_has_its_true_open_smooth_domain :
    IsOpen nativeOriginalNearHorizonSafe ∧
      ContDiffOn ℝ ∞ nativeOriginalHorizonNormalization nativeOriginalNearHorizonSafe := by
  let U : Set Z := {z | 0<1+z.1}
  have Uo : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_fst)
  have Ulam : ContDiffOn ℝ ∞ (fun z:Z=>(1-z.1)/(1+z.1)) U :=
    (contDiff_const.sub contDiff_fst).contDiffOn.div (contDiff_const.add contDiff_fst).contDiffOn
      (fun z hz=>(show 0<1+z.1 from hz).ne')
  have uq : ContDiffOn ℝ ∞ nativeOriginalNearHorizonQ U :=
    contDiffOn_const.sub (Ulam.mul (contDiff_fst.comp contDiff_snd).contDiffOn)
  have high : ContDiff ℝ ∞ (fun z:Z=>(z.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have χ : ContDiff ℝ ∞ nativeOriginalNearHorizonChi := by
    have u : ContDiff ℝ ∞ (fun z:Z=>z.2.2) := contDiff_snd.comp contDiff_snd
    exact u.add (high.mul (contDiff_const.sub u))
  have d : ContDiff ℝ ∞ nativeOriginalNearHorizonD := by
    have re : ContDiff ℝ ∞ (fun z:Z=>(nativeOriginalNearHorizonChi z).re) :=
      Complex.reCLM.contDiff.comp χ
    have im : ContDiff ℝ ∞ (fun z:Z=>(nativeOriginalNearHorizonChi z).im) :=
      Complex.imCLM.contDiff.comp χ
    change ContDiff ℝ ∞ (fun z:Z=>Complex.normSq (nativeOriginalNearHorizonChi z))
    simp_rw [Complex.normSq_apply]
    exact (re.mul re).add (im.mul im)
  have O : IsOpen nativeOriginalNearHorizonSafe :=
    (uq.continuousOn.isOpen_inter_preimage Uo isOpen_Ioi).inter (isOpen_Ioi.preimage d.continuous)
  have qS : ContDiffOn ℝ ∞ nativeOriginalNearHorizonQ nativeOriginalNearHorizonSafe :=
    uq.mono (fun z h=>h.1.1)
  have dS : ContDiffOn ℝ ∞ nativeOriginalNearHorizonD nativeOriginalNearHorizonSafe := d.contDiffOn
  have dPos : ∀z∈nativeOriginalNearHorizonSafe,0<nativeOriginalNearHorizonD z := fun z h=>h.2
  have qPos : ∀z∈nativeOriginalNearHorizonSafe,0<nativeOriginalNearHorizonQ z := fun z h=>h.1.2
  have lPos : ∀z∈nativeOriginalNearHorizonSafe,0<nativeOriginalNearHorizonL z :=
    fun z h=>div_pos (dPos z h) (qPos z h)
  have Lc : ContDiffOn ℝ ∞ nativeOriginalNearHorizonL nativeOriginalNearHorizonSafe :=
    dS.div qS (fun z h=>(qPos z h).ne')
  have mPos : ∀z∈nativeOriginalNearHorizonSafe,0<nativeOriginalNearHorizonMass z :=
    fun z h=>div_pos (sq_pos_of_pos h.1.1) (mul_pos (by norm_num) (lPos z h))
  have Mc : ContDiffOn ℝ ∞ nativeOriginalNearHorizonMass nativeOriginalNearHorizonSafe :=
    ((contDiff_const.add contDiff_fst).pow 2).contDiffOn.div (contDiffOn_const.mul Lc)
      (fun z h=>mul_ne_zero (by norm_num) (lPos z h).ne')
  have qI := qS.inv (fun z h=>(qPos z h).ne')
  have dI := dS.inv (fun z h=>(dPos z h).ne')
  have lI := Lc.inv (fun z h=>(lPos z h).ne')
  have mI := Mc.inv (fun z h=>(mPos z h).ne')
  have rq : ContDiffOn ℝ ∞ (fun z=>nativeOriginalNearHorizonL z^((-2:ℝ)/3)) nativeOriginalNearHorizonSafe := by
    intro z hz
    have A := Lc.contDiffAt (O.mem_nhds hz)
    have B : ContDiffAt ℝ ∞ (fun l:ℝ=>l^((-2:ℝ)/3)) (nativeOriginalNearHorizonL z) :=
      Real.contDiffAt_rpow_const_of_ne (lPos z hz).ne'
    exact (B.comp z A).contDiffWithinAt
  exact ⟨O,qS.prodMk (dS.prodMk (Lc.prodMk (Mc.prodMk (qI.prodMk (dI.prodMk (lI.prodMk
    (mI.prodMk (dS.mul rq))))))))⟩

theorem one_actual_bounded_original_horizon_coefficient_body_has_uniform_native_normalization_jets_through_order_two
    (B K : ℝ) :
    let W := nativeOriginalNearHorizonCompactBody B K
    IsCompact W ∧ W⊆nativeOriginalNearHorizonSafe ∧
    ContDiffOn ℝ ∞ nativeOriginalHorizonNormalization nativeOriginalNearHorizonSafe ∧
    ∃M≥0,∀z∈W,
      ‖nativeOriginalHorizonNormalization z‖≤M ∧
      ‖fderiv ℝ nativeOriginalHorizonNormalization z‖≤M ∧
      ‖fderiv ℝ (fderiv ℝ nativeOriginalHorizonNormalization) z‖≤M := by
  intro W
  obtain ⟨O,S⟩ := the_actual_s_parametric_projective_normalization_has_its_true_open_smooth_domain
  have U : IsCompact {u : ℂ | ‖u‖≤K ∧ 1/4≤u.re} := by
    have c : IsClosed {u : ℂ | ‖u‖≤K ∧ 1/4≤u.re} :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    exact (isCompact_closedBall (0:ℂ) K).of_isClosed_subset c (fun u hu=>by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hu.1)
  have wc : IsCompact W := isCompact_Icc.prod (isCompact_Icc.prod U)
  have into : W⊆nativeOriginalNearHorizonSafe := by
    intro z hz
    have sp : 0<1+z.1 := by have T : 0≤z.1 := hz.1.1; linarith
    have s₁ : z.1≤1 := hz.1.2
    have lp : 0≤(1-z.1)/(1+z.1) := div_nonneg (sub_nonneg.mpr s₁) sp.le
    have l₁ : (1-z.1)/(1+z.1)≤1 := (div_le_iff₀ sp).2 (by have T : 0≤z.1 := hz.1.1; linarith)
    have q : 0<nativeOriginalNearHorizonQ z := by
      have fp : z.2.1≤1/2 := hz.2.1.2
      have p := mul_le_mul_of_nonneg_left fp lp
      have q := mul_le_mul_of_nonneg_right l₁ (by norm_num : (0:ℝ)≤1/2)
      unfold nativeOriginalNearHorizonQ
      linarith only [p,q]
    have ur : 1/4≤z.2.2.re := hz.2.2.2
    have χeq : nativeOriginalNearHorizonChi z=((1-z.1:ℝ):ℂ)*z.2.2+(z.1:ℂ) := by
      unfold nativeOriginalNearHorizonChi
      simp only [Complex.ofReal_sub,Complex.ofReal_one]
      ring
    have χ : 1/4≤(nativeOriginalNearHorizonChi z).re := by
      have T : 0≤z.1 := hz.1.1
      have A := mul_le_mul_of_nonneg_left ur (sub_nonneg.mpr s₁)
      rw [χeq]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      linarith only [T,A]
    have N : 0<nativeOriginalNearHorizonD z := by
      rw [nativeOriginalNearHorizonD,Complex.normSq_apply]
      have r : 0<(nativeOriginalNearHorizonChi z).re :=
        (by norm_num : (0:ℝ)<1/4).trans_le χ
      nlinarith only [sq_pos_of_pos r,sq_nonneg (nativeOriginalNearHorizonChi z).im]
    exact ⟨⟨sp,q⟩,N⟩
  let G := nativeOriginalHorizonNormalization
  let size := fun z=>‖G z‖+‖fderiv ℝ G z‖+‖fderiv ℝ (fderiv ℝ G) z‖
  have S' : ContDiffOn ℝ ∞ (fderiv ℝ G) nativeOriginalNearHorizonSafe :=
    S.fderiv_of_isOpen O (by simp)
  have S'' : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G)) nativeOriginalNearHorizonSafe :=
    S'.fderiv_of_isOpen O (by simp)
  have sizeC : ContinuousOn size W := by
    have v : ContinuousOn (fun z:Z=>‖G z‖) nativeOriginalNearHorizonSafe := S.continuousOn.norm
    have d₁ : ContinuousOn (fun z:Z=>‖fderiv ℝ G z‖) nativeOriginalNearHorizonSafe := S'.continuousOn.norm
    let F₂ := Z→L[ℝ] (Z→L[ℝ] P)
    have norm₂ := @continuous_norm F₂ (inferInstance : SeminormedAddGroup F₂)
    have d₂ : ContinuousOn (fun z:Z=>‖fderiv ℝ (fderiv ℝ G) z‖) nativeOriginalNearHorizonSafe :=
      norm₂.comp_continuousOn S''.continuousOn
    have b : ContinuousOn size nativeOriginalNearHorizonSafe := (v.add d₁).add d₂
    exact b.mono into
  refine ⟨wc,into,S,?_⟩
  by_cases N : W.Nonempty
  · obtain ⟨z,hz,zMax⟩ := wc.exists_isMaxOn (f:=size) N sizeC
    refine ⟨size z,by dsimp only [size];positivity,?_⟩
    intro y hy
    have H' : size y≤size z := zMax hy
    have H : ‖G y‖+‖fderiv ℝ G y‖+‖fderiv ℝ (fderiv ℝ G) y‖≤size z := H'
    change ‖G y‖≤size z ∧ ‖fderiv ℝ G y‖≤size z ∧ ‖fderiv ℝ (fderiv ℝ G) y‖≤size z
    exact ⟨by linarith only [H,norm_nonneg (fderiv ℝ G y),norm_nonneg (fderiv ℝ (fderiv ℝ G) y)],
      by linarith only [H,norm_nonneg (G y),norm_nonneg (fderiv ℝ (fderiv ℝ G) y)],
      by linarith only [H,norm_nonneg (G y),norm_nonneg (fderiv ℝ G y)]⟩
  · exact ⟨0,le_rfl,fun z hz=>(N ⟨z,hz⟩).elim⟩
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.one_actual_bounded_original_horizon_coefficient_body_has_uniform_native_normalization_jets_through_order_two
