import TOD2_REALIZATION_ACTUAL_CONVERSE_CUT_SIGNED_TIME_R4
import TOD2_REALIZATION_KN_ACTUAL_CUTOFF_TEMPORAL_SQUARE_R3
import TOD2_REALIZATION_KN_OPPOSITE_SIGN_ACTUAL_TIME_PRIMITIVE_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Real C30R cutoff time for the same signed KN collar. The cutoff
acts on the radial derivative, not on the divergent primitive. One
gets the exact same root sphere at finite signed time and the exact
old time on the whole exterior outside a compact radial transition. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric ConverseCut
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def actualKNCutRadialBump (P:Parameters) (ρ:ℝ) (hρ:0<ρ) : ContDiffBump (outer P) where
  rIn:=ρ
  rOut:=2*ρ
  rIn_pos:=hρ
  rIn_lt_rOut:=by linarith only [hρ]

theorem kn_actual_cutoff_radial_plateaux (P:Parameters) (ρ:ℝ) (hρ:0<ρ) :
    let χ:ℝ→ℝ:=actualKNCutRadialBump P ρ hρ
    ContDiff ℝ ∞ χ ∧
    (∀r,0≤χ r ∧ χ r≤1) ∧
    (∀r∈Ioo (outer P) (outer P+ρ),χ r=1) ∧
    (∀r:ℝ,outer P+2*ρ≤r→χ r=0) := by
  intro χ
  let b:=actualKNCutRadialBump P ρ hρ
  refine ⟨b.contDiff,fun _=>⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro r R
    apply b.one_of_mem_closedBall
    change dist r (outer P)≤ρ
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr R.1.le)]
    linarith only [R.2]
  · intro r R
    by_contra! h
    have W : r∈Function.support (b:ℝ→ℝ) := h
    rw [b.support_eq] at W
    have L : dist r (outer P)<2*ρ := Metric.mem_ball.mp W
    have g : 0≤r-outer P := by linarith only [R,hρ]
    rw [Real.dist_eq,abs_of_nonneg g] at L
    linarith only [R,L]

theorem kn_actual_original_signed_cut_clock_global
    (P:Parameters) (ε ρ τ₀:ℝ) (e:ε^2=1) (hρ:0<ρ) :
    let b:=outer P
    let R:=b+2*ρ
    let χ:ℝ→ℝ:=actualKNCutRadialBump P ρ hρ
    let q:=fun r=>ε*(radialA P r/radialDelta P r-1)
    let W:=actualOuterNormalizedRadialCorrection χ q R
    (∀r>b,HasDerivAt W (knCutoffRadialTimeCoefficient P ε (χ r) r) r) ∧
    (∀r≥R,W r=0) ∧
    (∀r>b,∀s:ℝ,0≤s→s≤1→
      knOriginalTemporalRadialCovectorSquare P r s (knCutoffRadialTimeCoefficient P ε (χ r) r)<0) ∧
    ∃c:ℝ,∀r∈Ioo b (b+ρ),∀τ:ℝ,τ+W r=τ₀→
      τ+ε*originalKNExteriorClockCorrection P r=c+ε*(r-b) := by
  intro b R χ q W
  have hR : b<R := by dsimp only [R];linarith only [hρ]
  obtain ⟨C,B,I,O⟩ := kn_actual_cutoff_radial_plateaux P ρ hρ
  have A : Continuous (radialA P) := by unfold radialA;fun_prop
  have D : Continuous (radialDelta P) := by unfold radialDelta;fun_prop
  have Δ (r:ℝ) (h:r∈Ioi b) : radialDelta P r≠0 := by
    obtain ⟨_,d,_,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r 0
      (show outer P<r from h) le_rfl zero_le_one
    exact d.ne'
  have qc : ContinuousOn q (Ioi b) := continuousOn_const.mul
    ((A.continuousOn.div D.continuousOn Δ).sub continuousOn_const)
  have zeroOutside (s:ℝ) (S:R≤s) : χ s=0 := O s S
  have price : ContinuousOn (fun r=>χ r*q r) (Ioi b) := C.continuous.continuousOn.mul qc
  have Wd (r:ℝ) (r0:b<r) : HasDerivAt W (χ r*q r) r :=
    original_cut_actual_radial_primitive_derivative χ q b R r hR r0 price
  refine ⟨fun r hr=>?_,?_,fun r hr s s0 s1=>?_,?_⟩
  · have M := Wd r hr
    convert M using 1
    unfold knCutoffRadialTimeCoefficient q
    ring
  · have atR : W R=0 := intervalIntegral.integral_same
    intro r gr
    have deriv (s:ℝ) (S:s∈Ici R) : HasDerivAt W 0 s := by
      have T := Wd s (hR.trans_le S)
      rw [zeroOutside s S,zero_mul] at T
      exact T
    have M := Convex.norm_image_sub_le_of_norm_deriv_le (f:=W) (C:=0)
      (fun s S=>(deriv s S).differentiableAt) (fun s S=>by rw [(deriv s S).deriv,norm_zero])
      (convex_Ici R) (show R∈Ici R from (mem_Ici).mpr (le_refl R)) gr
    rw [atR,sub_zero,zero_mul] at M
    exact norm_eq_zero.mp (le_antisymm M (norm_nonneg _))
  · exact kn_actual_cutoff_temporal_covector_remains_timelike P ε (χ r) r s e
      (B r).1 (B r).2 hr s0 s1
  · have G (r:ℝ) (r0:r∈Ioo b (b+ρ)) :
        HasDerivAt (fun s=>ε*originalKNExteriorClockCorrection P s) (q r+ε) r := by
      have V := (kn_actual_clock_correction_has_original_derivative P r r0.1).const_mul ε
      apply V.congr_deriv
      unfold q
      ring
    exact original_cut_plateau_has_exact_finite_signed_clock χ q
      (fun s=>ε*originalKNExteriorClockCorrection P s) b R ρ ε τ₀ hR hρ price I G

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_cutoff_radial_plateaux
#print axioms EMClassification.KNConverse.kn_actual_original_signed_cut_clock_global
