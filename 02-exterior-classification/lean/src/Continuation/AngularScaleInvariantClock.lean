import C30RLead14ScaleInvariantCollarClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap MeasureTheory
open scoped Topology ContDiff Manifold
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 0 in
/-- In a model or interpolated band the angular part of the normal
may vary with the radius. Integrate that true angular speed along a
prescribed radial segment; differentiating a radius-dependent frozen
rotation instead would introduce an uncontrolled clock-times-radius
term. The phase at either endpoint can be prescribed exactly. -/
theorem c30rLead14_radius_dependent_shift_uses_the_same_scale_invariant_clock_for_all_rays
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (Ξ : ℝ×ℝ→B) (O : Set (ℝ×ℝ)) (Oo : IsOpen O)
    (domain : ∀ θ r,r∈Icc (0:ℝ) 1→(θ,r)∈O)
    (S : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) CutModel 1 Ξ O)
    (speed : ℝ→ℝ) (speedC : Continuous speed)
    (δ M : ℝ) (δ0 : 0<δ) (M0 : 0≤M)
    (prices : ∀ θ r,r∈Icc (0:ℝ) 1 →
      let x := Ξ (θ,r)
      let J : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (θ,r)
      let V := (-speed r) • J (1,0)
      let W := J (0,1)
      filledADMShiftPair (A x) (h x) (Z x) 1 (1,V) (1,V)≤ -δ ∧
      |h x (V+Z x) W+h x W (V+Z x)|≤M ∧ h x W W≤M) :
    let k := 1+2*M/δ
    0 < k ∧ ∀ (l r : ℝ), l ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 →
      ∃ Δ : ℝ, ∀ τ θ,
        actualFillingOriginalSplitPiece A h Z 1 (τ,Ξ (θ,l)) (τ+k,Ξ (θ+Δ,r)) ∧
        actualFillingOriginalSplitPiece A h Z 1 (τ,Ξ (θ-Δ,l)) (τ+k,Ξ (θ,r)) := by
  intro k
  obtain ⟨k0,timelike⟩ := c30rLead14_same_corotating_ADM_block_pays_both_radial_signs_with_scale_invariant_clock δ M δ0 M0
  refine ⟨k0,?_⟩
  intro l r L R
  let d := r-l
  let ρ := fun s : ℝ=>l+s*d
  let a := fun s : ℝ=> -k*speed (ρ s)
  let P := fun s : ℝ=>∫ z in (0:ℝ)..s,a z
  have ρC : Continuous ρ := continuous_const.add (continuous_id.mul continuous_const)
  have aC : Continuous a := continuous_const.mul (speedC.comp ρC)
  have iD (s : ℝ) : HasDerivAt P (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (aC.intervalIntegrable 0 s)
      (aC.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) aC.continuousAt
  have rD (s : ℝ) : HasDerivAt ρ d s := by
    convert ((hasDerivAt_id' s).mul_const d).const_add l using 1 <;> simp
  have bounded (s : ℝ) (S : s∈Icc (0:ℝ) 1) : ρ s∈Icc (0:ℝ) 1 := by
    constructor
    · have x := mul_nonneg (sub_nonneg.mpr S.2) L.1
      have y := mul_nonneg S.1 R.1
      dsimp only [ρ,d]
      nlinarith only [x,y]
    · have x := mul_nonneg (sub_nonneg.mpr S.2) (sub_nonneg.mpr L.2)
      have y := mul_nonneg S.1 (sub_nonneg.mpr R.2)
      dsimp only [ρ,d]
      nlinarith only [x,y]
  have d1 : |d|≤1 := abs_le.mpr ⟨by dsimp only [d]; linarith only [L.2,R.1],
    by dsimp only [d]; linarith only [L.1,R.2]⟩
  have path (τ θ : ℝ) : actualFillingOriginalSplitPiece A h Z 1 (τ,Ξ (θ,l))
      (τ+k,Ξ (θ+P 1,r)) := by
    let t := fun s : ℝ=>τ+k*s
    let zeta := fun s : ℝ=>(θ+P s,ρ s)
    let x := Ξ∘zeta
    have zO (s : ℝ) (s0 : s∈Icc (0:ℝ) 1) : zeta s∈O := domain _ _ (bounded s s0)
    have tD (s : ℝ) : HasDerivAt t k s := by
      convert ((hasDerivAt_id' s).const_mul k).const_add τ using 1 <;> simp
    have zD (s : ℝ) : HasDerivAt zeta (a s,d) s := ((iD s).const_add θ).prodMk (rD s)
    have cZ : Continuous zeta := continuous_iff_continuousAt.mpr (fun s=>(zD s).continuousAt)
    have cT : Continuous t := continuous_iff_continuousAt.mpr (fun s=>(tD s).continuousAt)
    refine ⟨t,x,?_,?_,cT.continuousOn,S.continuousOn.comp cZ.continuousOn zO,?_⟩
    · simp [t,x,zeta,P,ρ]
    · have endR : l+d=r := by dsimp only [d]; ring
      simp [t,x,zeta,ρ,endR]
    · intro s s0
      have U := Ioo_subset_Icc_self s0
      have XF : MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (zeta s) :=
        (S.contMDiffAt (Oo.mem_nhds (zO s U))).mdifferentiableAt (by simp)
      have ZF : MDifferentiableAt RModel 𝓘(ℝ,ℝ×ℝ) zeta s :=
        mdifferentiableAt_iff_differentiableAt.mpr (zD s).differentiableAt
      let J : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (zeta s)
      have ji : mfderiv RModel 𝓘(ℝ,ℝ×ℝ) zeta s (show ℝ from 1)=(a s,d) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ zeta s (1:ℝ)=(a s,d)
        rw [(zD s).hasFDerivAt.fderiv]
        simp
      have dX : mfderiv RModel CutModel x s (show ℝ from 1)=J (a s,d) := by
        unfold x
        rw [mfderiv_comp s XF ZF]
        change J (mfderiv RModel 𝓘(ℝ,ℝ×ℝ) zeta s (show ℝ from 1))=J (a s,d)
        rw [ji]
      let V := (-speed (ρ s)) • J (1,0)
      let W := J (0,1)
      have jsrc : J (a s,d)=k • V+d • W := by
        dsimp only [V,W]
        rw [smul_smul,←map_smul,←map_smul,←map_add]
        congr 1
        ext <;> simp [a] <;> ring
      refine ⟨(tD s).differentiableAt,XF.comp s ZF,?_⟩
      dsimp only
      rw [(tD s).deriv,dX,jsrc]
      refine ⟨k0,?_⟩
      have p := prices (zeta s).1 (zeta s).2 (bounded s U)
      exact timelike (A (x s)) (h (x s)) (Z (x s)) V W p.1 p.2.1 p.2.2 d d1
  refine ⟨P 1,fun τ θ=>⟨path τ θ,?_⟩⟩
  simpa only [sub_add_cancel] using path τ (θ-P 1)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_radius_dependent_shift_uses_the_same_scale_invariant_clock_for_all_rays
