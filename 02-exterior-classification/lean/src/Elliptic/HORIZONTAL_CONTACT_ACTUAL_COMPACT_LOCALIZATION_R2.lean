import TOD4_SCHAUDER_ACTUAL_HESSIAN_L2_ENERGY_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! One fixed cutoff supplies compact representatives of the
original physical q, flux and reaction on a smaller box. All
same-field derivatives are preserved as germs, including at the
closed testing ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualContact_one_local_cutoff (r s R : ℝ) (hrs : r<s) (hs : 0<s) (hsR : s<R) :
    ∃ χ : SpaceModel→ℝ,ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x,0≤χ x) ∧
      (tsupport χ⊆ball (0:SpaceModel) R) ∧
      ∀ x∈closedBall (0:SpaceModel) r,χ=ᶠ[𝓝 x] fun _=>(1:ℝ) := by
  let L := (s+R)/2
  have hsL : s<L := by dsimp [L];linarith only [hsR]
  have hLR : L<R := by dsimp [L];linarith only [hsR]
  let b : ContDiffBump (0:SpaceModel) := ⟨s,L,hs,hsL⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun _=>b.nonneg,?_,?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball hLR
  · intro x hx
    have hx' : x∈ball (0:SpaceModel) s := closedBall_subset_ball hrs hx
    exact (isOpen_ball.eventually_mem hx').mono (fun y hy=>b.one_of_mem_closedBall (ball_subset_closedBall hy))

theorem actualContact_local_compact_representative
    (U : Set SpaceModel) (hU : IsOpen U) (χ f : SpaceModel→ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) (hSupp : tsupport χ⊆U)
    (hf : ContDiffOn ℝ ∞ f U) :
    let F := fun x=>χ x*f x
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ((∀ x,0≤χ x)→(∀ x∈U,0≤f x)→∀ x,0≤F x) := by
  let F := fun x=>χ x*f x
  have hC₀ : HasCompactSupport F := hχC.mul_right
  refine ⟨?_,hC₀,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hX : x∉tsupport χ := fun h=>hx (hSupp h)
      have hN : ∀ᶠ y in 𝓝 x,y∉tsupport χ :=
        isClosed_tsupport χ |>.isOpen_compl.eventually_mem hX
      have hEq : (fun _ : SpaceModel=>(0:ℝ))=ᶠ[𝓝 x] F := hN.mono (fun y hy=>by
        change 0=χ y*f y
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
      exact contDiffAt_const.congr_of_eventuallyEq hEq.symm
  · intro hχ0 hf0 x
    by_cases hx : x∈U
    · exact mul_nonneg (hχ0 x) (hf0 x hx)
    · have hX : x∉tsupport χ := fun h=>hx (hSupp h)
      change 0≤χ x*f x
      rw [image_eq_zero_of_notMem_tsupport hX,zero_mul]

theorem actualContact_fix_germ_under_common_cutoff
    (χ f : SpaceModel→ℝ) (x : SpaceModel)
    (hχ : χ=ᶠ[𝓝 x] fun _=>(1:ℝ)) :
    (fun y=>χ y*f y)=ᶠ[𝓝 x] f := hχ.mono (fun y hy=>by
      change χ y=1 at hy
      change χ y*f y=f y
      rw [hy,one_mul])

theorem actualContact_local_flux_family
    (r s R : ℝ) (hrs : r<s) (hs : 0<s) (hsR : s<R) (F : Ix3→SpaceModel→ℝ)
    (L q : SpaceModel→ℝ)
    (hF : ∀ i,ContDiffOn ℝ ∞ (F i) (ball (0:SpaceModel) R))
    (hL : ContDiffOn ℝ ∞ L (ball (0:SpaceModel) R))
    (hq : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R))
    (hq0 : ∀ x∈ball (0:SpaceModel) R,0≤q x) :
    ∃ F' : Ix3→SpaceModel→ℝ,∃ L' q' : SpaceModel→ℝ,
      (∀ i,ContDiff ℝ ∞ (F' i) ∧ HasCompactSupport (F' i)) ∧
      ContDiff ℝ ∞ L' ∧ ContDiff ℝ ∞ q' ∧ HasCompactSupport q' ∧ (∀ x,0≤q' x) ∧
      ∀ x∈closedBall (0:SpaceModel) r,
        (∀ i,F' i=ᶠ[𝓝 x] F i) ∧ L'=ᶠ[𝓝 x] L ∧ q'=ᶠ[𝓝 x] q := by
  obtain ⟨χ,hχ,hχK,hχ0,hSupp,hLocal⟩ := actualContact_one_local_cutoff r s R hrs hs hsR
  let F' := fun i y=>χ y*F i y
  let L' := fun y=>χ y*L y
  let q' := fun y=>χ y*q y
  have H (f : SpaceModel→ℝ) (hf : ContDiffOn ℝ ∞ f (ball (0:SpaceModel) R)) :=
    actualContact_local_compact_representative _ isOpen_ball χ f hχ hχK hSupp hf
  refine ⟨F',L',q',fun i=>⟨(H (F i) (hF i)).1,(H (F i) (hF i)).2.1⟩,(H L hL).1,
    (H q hq).1,(H q hq).2.1,(H q hq).2.2 hχ0 hq0,?_⟩
  intro x hx
  exact ⟨fun i=>actualContact_fix_germ_under_common_cutoff χ (F i) x (hLocal x hx),
    actualContact_fix_germ_under_common_cutoff χ L x (hLocal x hx),
    actualContact_fix_germ_under_common_cutoff χ q x (hLocal x hx)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualContact_one_local_cutoff
#print axioms EMClassification.Tod4.actualContact_local_compact_representative
#print axioms EMClassification.Tod4.actualContact_local_flux_family